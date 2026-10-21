#!/bin/bash
# Fail if any proof is admitted.  [MRUtils.todo] is an extraction stub that no
# proof uses, so it is not checked here.

found=$(git grep -nE '^\s*Admitted\.|(^|[^A-Za-z_.])admit\.' -- '*.v')
if [[ -z "$found" ]]
then
    echo "No admitted proofs found"
    exit 0
else
    echo "Found admitted proofs:"
    echo "$found"
    exit 1
fi
