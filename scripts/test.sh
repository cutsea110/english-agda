#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
agda --version
# Use the same module roots as agda-mode, including test/negative.
check=(agda --no-default-libraries --safe)
"${check[@]}" test/Positive.agda

# Match the message immediately after the fixture's source location.
# Agda 2.6.4.3 has no error tag. Agda 2.9.0 tags errors and wraps terms.
matches_diagnostic() {
  local output=$1 name=$2 tag=$3 legacy=$4 current=${5:-$4}
  local header=${output%%$'\n'*} body
  local range='[0-9]+[,.][0-9]+(-[0-9]+)?'
  body=$(printf '%s\n' "${output#*$'\n'}" | tr -s '[:space:]' ' ')
  [[ ${header##*/} =~ ^"$name.agda:"$range$ && $body == "$legacy "* ]] ||
    [[ ${header##*/} =~ ^"$name.agda:"$range": error: [$tag]"$ && $body == "$current "* ]]
}

reject() {
  local name=$1 source="test/negative/$1.agda" output status
  # Suppress progress lines so the first line identifies the failing file.
  if output=$("${check[@]}" -v0 "$source" 2>&1); then
    echo "Unexpectedly accepted: $source" >&2
    exit 1
  else
    status=$?
  fi
  if [[ $status -ne 42 ]] || ! matches_diagnostic "$output" "$@"; then
    printf 'Unexpected diagnostic for %s (exit %d):\n%s\n' "$source" "$status" "$output" >&2
    exit 1
  fi
  printf 'Expected rejection: %s\n' "$name"
}

reject_unequal() {
  local name=$1 left=$2 right=$3 type=$4
  reject "$name" UnequalTerms "$left != $right of type $type" \
    "The terms $left and $right are not equal at type $type"
}

for source in test/negative/*.agda; do
  name=$(basename "$source" .agda)
  case "$name" in
    ToughPassive|ToughIntransitive|ToughSaturated)
      reject "$name" InstanceNoCandidate 'No instance of type NonSubject closed was found in scope.' ;;
    ConjunctWeather|ImperativeWeather|SubjectControlExpletive|RaisingMismatch|InstrumentExpletive|NominalExpletive|ParticipleWeather|DepictiveWeather|AbsolutePartMismatch|PerceptionMismatch|TellExpletive|FrontedWeather|NegatedControlWeather|PurposeWeather)
      reject_unequal "$name" weather referential SubjectKind ;;
    PastMust) reject "$name" InstanceNoCandidate 'No instance of type HasForm past mustM was found in scope.' ;;
    ExcludedState|LookNominal|ArrivalObject) reject_unequal "$name" excluded permitted Usage ;;
    UndecidedState|UnassessedNaming|ParticleMismatch|UnassessedPrepPassive) reject_unequal "$name" undecided permitted Usage ;;
    DepictiveManner) reject_unequal "$name" happyA carefulA Adjective ;;
    KeepNominal|FindNominal) reject_unequal "$name" adjective-C noun-C ComplementCategory ;;
    ConjunctThere|ObjectControlExpletive) reject_unequal "$name" existential referential SubjectKind ;;
    ObjectRaisingMismatch) reject_unequal "$name" weather existential SubjectKind ;;
    ExtrapositionWeather) reject_unequal "$name" extraposed weather SubjectKind ;;
    ExtrapositionObject) reject_unequal "$name" referential extraposed SubjectKind ;;
    DifficultThat)
      reject "$name" UnequalTypes 'ClauseAdjective !=< FiniteAdjective' \
        'The type ClauseAdjective is not a subtype of FiniteAdjective' ;;
    QuantitySubjectGap|ImperativeGap|PurposeThatGap|InitialPurposeGap|NegativeGerundGap|UnfilledGap|RelativeEscape|UnfilledAdjunct|UnfilledPolar|NominalInfinitiveGap|PurposeGap|\
    ParticipleGap|GerundSubjectGap|DepictiveGap|AbsolutePartGap|PassiveEcmGap|ExtrapositionGap|ModalGap|CleftSubjectGap|CorrelativeGap|ExclamationGap|\
    FreeRelativeGap|EverMatrixGap|EverCircumstanceGap|QuoteGap|PhonePurposeGap|MeasureGap|ContentGap|EventRelativeGap|AdverbQuestionGap)
      reject_unequal "$name" direct-object closed Gap ;;
    ConjunctEvent|GerundComplementSubject) reject_unequal "$name" eventive referential SubjectKind ;;
    TryOvertGerund) reject_unequal "$name" enjoyV try-ingV '(ComplementPredicate gerund)' ;;
    PastParticipleActive) reject_unequal "$name" lexical passive-head Head ;;
    QuantityObjectFilled|MarkedPurposeGap|RaisedToughSaturated|WhResumptive|WhoseResumptive|WhomSubject|QuestionEscape|ContactClosed|InfinitiveObjectFilled|EnoughFilled|CleftFilled|CorrelativeFilled|ExclamationFilled|FreeRelativeFilled)
      reject_unequal "$name" closed direct-object Gap ;;
    DurationDistance|WidthDuration) reject_unequal "$name" spatial temporal Dimension ;;
    AgeDistance) reject_unequal "$name" temporal spatial Dimension ;;
    PriceDuration) reject_unequal "$name" temporal monetary Dimension ;;
    DistanceSleep|DistanceQuestionSleep|WhyPredicate|AbsoluteYounger|ContentBook|ContentZero|ParticlePronoun) reject_unequal "$name" false true Bool ;;
    EmphaticCopula) reject_unequal "$name" linking lexical Head ;;
    EmphaticPassive) reject_unequal "$name" passive-head lexical Head ;;
    InvertedNot|EverNegative) reject_unequal "$name" negative positive Polarity ;;
    SupplementThat|SupplementZero|SupplementPredicate) reject_unequal "$name" restrictive supplementary RelativeUse ;;
    CleftWhoBook|AppositionName|FrontedWho) reject_unequal "$name" nonpersonal personal HeadClass ;;
    WhoBook|WhomBook) reject_unequal "$name" personal nonpersonal HeadClass ;;
    ParticleAsPrep) reject_unequal "$name" direct-object prep-object Gap ;;
    WhWrongGap) reject_unequal "$name" prep-object direct-object Gap ;;
    FrontedCoordinate) reject_unequal "$name" 'subordinate ifC' 'coordinate andC' Connector ;;
    EllipsisMismatch) reject_unequal "$name" sleepV 'lexical-sv (licensed-use leaveL refl)' Unary ;;
    EnjoyInfinitive) reject_unequal "$name" gerund to-infinitive ComplementForm ;;
    EnjoyThat) reject_unequal "$name" gerund finite-that ComplementForm ;;
    ThinkQuestion) reject_unequal "$name" finite-that finite-question ComplementForm ;;
    WonderThat) reject_unequal "$name" finite-question finite-that ComplementForm ;;
    ExplainDoubleObject) reject_unequal "$name" to-only alternating DativeFrame ;;
    BothSingular|EnoughSingular|OneOfSingular) reject_unequal "$name" plural singular Number ;;
    IndefiniteMass|ArticleMass|FewerMass|ExclamationMass|EverWhichMass|AppositionMass|WhoseMass|HowManyMass) reject_unequal "$name" mass count Countability ;;
    LessCount|HowMuchCount) reject_unequal "$name" count mass Countability ;;
    EveryPlural|OneOfPlural) reject_unequal "$name" singular plural Number ;;
    ReflexiveExpletive|ForMismatch|SharedPartWeather|AbleWeather|LinkWeather) reject_unequal "$name" referential weather SubjectKind ;;
    FreeVariable) reject_unequal "$name" 1 0 Agda.Builtin.Nat.Nat ;;
    FiniteAfterDo|FiniteAfterModal|DoubleModal) reject_unequal "$name" finite bare VerbForm ;;
    IngAfterPerfect) reject_unequal "$name" ing participle VerbForm ;;
    WereBecause) reject_unequal "$name" ifC becauseC Subordinator ;;
    ImperativeNumber|SelectionViolation|MakeParticiple|LetPassive|WereLexical|WerePerfect|WereResult|\
    ExclamationCategory|ExclamationHowever|QuestionWhatDegree|EverWhatDegree|AskStatement|TellQuestion) reject_unequal "$name" false true Bool ;;
    *) echo "Missing expected diagnostic for $source" >&2; exit 1 ;;
  esac
done
echo 'All positive and negative checks passed.'
