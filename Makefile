.PHONY: build test clean

build:
	agda --no-libraries --safe -i src -i test test/Positive.agda

test:
	bash scripts/test.sh

clean:
	rm -rf -- _build
