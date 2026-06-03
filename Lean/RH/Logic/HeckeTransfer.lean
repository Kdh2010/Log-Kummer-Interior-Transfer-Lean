namespace RH

/-
  Hecke eigenvalue transfer.

  Paper notation:
  gamma    : boundary class
  ctilde   : interior class Phihat gamma
  Phihat   : log--Kummer interior transfer
  Tpartial : boundary Hecke/Satake action
  Tbang    : interior Hecke action
  lam      : eigenvalue
-/

theorem interior_eigen_of_boundary_eigen
    (Hbd Hint GoodPrime Scalar : Type)
    (gamma : Hbd)
    (ctilde : Hint)
    (Phihat : Hbd -> Hint)

    (Tpartial : GoodPrime -> Hbd -> Hbd)
    (Tbang : GoodPrime -> Hint -> Hint)

    (smulHbd : Scalar -> Hbd -> Hbd)
    (smulHint : Scalar -> Hint -> Hint)

    (ctilde_def : ctilde = Phihat gamma)

    (Phihat_smul :
      forall (a : Scalar) (x : Hbd),
        Phihat (smulHbd a x) = smulHint a (Phihat x))

    (hecke_equivariance :
      forall (ell : GoodPrime) (x : Hbd),
        Phihat (Tpartial ell x) =
        Tbang ell (Phihat x))

    (ell : GoodPrime)
    (lam : Scalar)

    (boundary_eigen :
      Tpartial ell gamma = smulHbd lam gamma) :
    Tbang ell ctilde = smulHint lam ctilde := by

  have h1 :
      Tbang ell ctilde =
      Tbang ell (Phihat gamma) := by
    exact congrArg (fun y => Tbang ell y) ctilde_def

  have h2 :
      Tbang ell (Phihat gamma) =
      Phihat (Tpartial ell gamma) := by
    exact (hecke_equivariance ell gamma).symm

  have h3 :
      Phihat (Tpartial ell gamma) =
      Phihat (smulHbd lam gamma) := by
    exact congrArg Phihat boundary_eigen

  have h4 :
      Phihat (smulHbd lam gamma) =
      smulHint lam (Phihat gamma) := by
    exact Phihat_smul lam gamma

  have h5 :
      smulHint lam (Phihat gamma) =
      smulHint lam ctilde := by
    exact congrArg (fun y => smulHint lam y) ctilde_def.symm

  exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5)))

end RH
