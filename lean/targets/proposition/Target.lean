import Mathlib

open scoped ComplexOrder MatrixOrder

/-- The amplification of a complex linear matrix map by the identity on
    matrices indexed by Fin m, expressed in the matrix-unit bases. -/
noncomputable def VomEndeDMajorization.amplification {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ →ₗ[ℂ]
      Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  let basis := Module.Basis.tensorProduct (Matrix.stdBasis ℂ (Fin n) (Fin n))
    (Matrix.stdBasis ℂ (Fin m) (Fin m))
  let coefficients := LinearMap.toMatrix basis basis (TensorProduct.map T LinearMap.id)
  let reindex := Equiv.prodProdProdComm (Fin n) (Fin n) (Fin m) (Fin m)
  Matrix.toLin (Matrix.stdBasis ℂ (Fin n × Fin m) (Fin n × Fin m))
    (Matrix.stdBasis ℂ (Fin n × Fin m) (Fin n × Fin m))
    (Matrix.reindex reindex reindex coefficients)

/-- Quantum channels preserve positive semidefiniteness at every amplification
    and preserve the trace on every input. -/
def VomEndeDMajorization.IsCPTP {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ (m : ℕ) ⦃X : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ⦄,
    X.PosSemidef → (VomEndeDMajorization.amplification T m X).PosSemidef) ∧
  ∀ X, Matrix.trace (T X) = Matrix.trace X

/-- The matrices reachable from A by a channel fixing the diagonal matrix D. -/
def VomEndeDMajorization.majorizationSet {n : ℕ} (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∃ T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
    VomEndeDMajorization.IsCPTP T ∧ T A = X ∧
      T (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (d i : ℂ))}

/-- The affirmative form of the finiteness question in vom Ende's Section 5. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (d : Fin n → ℝ), (∀ i, 0 < d i) →
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ∃ F : Finset (Matrix (Fin n) (Fin n) ℂ),
          ∀ X ∈ Set.extremePoints ℝ (VomEndeDMajorization.majorizationSet d A),
            ∃ Y ∈ F, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
              U * Matrix.diagonal (fun i => (d i : ℂ)) =
                Matrix.diagonal (fun i => (d i : ℂ)) * U ∧
              X = U * Y * star U
