import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6
import Proofs.ArtinGalois.ArtinGaloisHomogenizeNsHomogenizeWittCoeff4
import Proofs.WittSubspace.CoreArithmeticNs1322Prime100

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
open Arithmetic2.AllDegreesForm
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs (wittMvpolyPolyDef_44 artin_galois_eq_lem_1330 artin_galois_mem_lem_290 artin_galois_le_lem_1382 witt_subspace_mem_lem_182
  artin_galois_mem_lem_1048)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def injCoeffAbsDef_2 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def injAbsDef_4 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem inj_prop_lem_14 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (injAbsDef_4 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [injAbsDef_4]

private def IsMatrixEqPred40 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → MatrixLinearNs166 (AlgClosureLoc6 p) n (Option ζ)) :
    MatrixLinearNs166 (AlgClosureLoc6 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) :=
  ∑ f, wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (AlgClosureLoc6 p) n (injAbsDef_4 j f b) (R' f)

theorem witt_subspace_mem_of_prime_lem_40 (val_fld_5316 : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → MatrixLinearNs166 (AlgClosureLoc6 p) n ζ) (hR : ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : MatrixLinearNs166 (AlgClosureLoc6 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ),
      P ∈ IsSubmoduleAbsLePred p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ IsSubmoduleAbsLePred p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ IsSubmoduleAbsLePred p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p] (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (AlgClosureLoc6 p) _ x P = injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) ∧
        ev (AlgClosureLoc6 p) _ x Q = ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) +
          injCoeffAbsDef_2 p n (x (.inr (j, none))) * ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) := by
  have hpf : InjStruct36 p (AlgClosureLoc6 p) n := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.prime_prop_lem_34 p (AlgClosureLoc6 p) n
  choose R' hR' using fun f => val_fld_5316 p (AlgClosureLoc6 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_40426 : ∀ f b, pull p (AlgClosureLoc6 p) n (injAbsDef_4 (ι := ι) j f b) (R' f) ∈ IsSubmoduleAbsLePred p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (inj_prop_lem_14 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' f).1)
  have h_step_hyp_44948 : ∀ c b, IsMatrixEqPred40 (ι := ι) p n j c b R' ∈ IsSubmoduleAbsLePred p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_40426 f b)
  have h_step_hyp_9314 : ∀ f, pull p (AlgClosureLoc6 p) n (injAbsDef_4 (ι := ι) j f true) (R' f) ∈
      IsSubmoduleAbsLePred p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (inj_prop_lem_14 j f true)).1 τ _ _ (artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => simpa [injAbsDef_4] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have zmodDef_48 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
      (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (AlgClosureLoc6 p) _ x (pull p (AlgClosureLoc6 p) n (injAbsDef_4 j f b) (R' f)) =
        injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (inj_prop_lem_14 j f b)).2.2.1 S x]
    have he : x ∘ injAbsDef_4 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [injAbsDef_4]
      | some i => simp only [Function.comp_apply, injAbsDef_4, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_step_hyp_31774 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
      (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (AlgClosureLoc6 p) _ x (IsMatrixEqPred40 p n j c b R') = ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, c))))) *
        injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [IsMatrixEqPred40, map_sum, map_mul, artin_galois_eq_lem_1330 hn, zmodDef_48 S x Z hx, mul_assoc]
    rfl
  refine ⟨wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inl (.inr (j, .inr 1))) * IsMatrixEqPred40 p n j 2 true R',
    IsMatrixEqPred40 p n j 3 false R' + wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inr (j, none)) * IsMatrixEqPred40 p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_mem_lem_290 hn τ _) (Submodule.sum_mem _ fun f _ =>
      witt_subspace_mem_lem_190 (witt_subspace_mem_lem_182 (artin_galois_mem_lem_290 hn τ _) (hτ.2 f).2.1) (h_step_hyp_9314 f))) (le_of_eq ?_)
    ring
  · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 2 true)) (by push_cast; linarith)
  · exact add_mem (witt_subspace_mem_lem_182 (h_step_hyp_44948 3 false) (by push_cast; linarith))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_step_hyp_31774 S x Z hx 2 true
    have h0 := h_step_hyp_31774 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, artin_galois_eq_lem_1330 hn, h1]
      rfl
    · rw [map_add, map_mul, artin_galois_eq_lem_1330 hn, h1, h0]
      rfl

end Arithmetic2.FixedDegree
