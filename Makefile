.PHONY: build test viewer test-viewer clean

build:
	agda --no-default-libraries --safe test/Positive.agda

test:
	bash scripts/test.sh

viewer:
	agda --no-default-libraries --safe --no-main --js --js-es6 --compile-dir=_build/tree-demo src/English/Patterns.agda
	node viewer/build.mjs

test-viewer: viewer
	node viewer/test.mjs

clean:
	rm -rf -- _build
