import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrimePart2
import Proofs.WittSubspace.WittSubspaceNs908PlaceWittSubspaceMemPart2
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceEqPart5
import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Proofs.WittSubspace.WittSubspaceNs908HomMatrixLinearEqPart2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 ackermannBound mvpolyPolySuppDef_14 hom mvpolyPolyAbsDef_80 mvpolyPolyDef_494 mvpolyPolyMvpolyDef_430 mvpolyPolyDef_304 IsMvpolyPolyLtPred4)

namespace MatrixLinearNs1528

def primeDef_100 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : ConvexMeasureNs106 fun _ : κ' => n) : ConvexMeasureNs106 fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem inj_prop_lem_20 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (primeDef_100 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [primeDef_100, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem matrix_linear_eq_lem_11036 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : CombinatoricsGraphNs4 fun _ : κ' => n) :
    deg_ne_lem p 1 (Finsupp.mapDomain (primeDef_100 n e) a) = deg_ne_lem p 1 a := by
  unfold deg_ne_lem
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem matrix_linear_mem_of_inj_lem_4 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : CoreArithmeticNs16 K fun _ : κ' => n}
    (hF : F ∈ IsSubmoduleAbsLePred4 p (fun _ : κ' => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 k) :
    rename (primeDef_100 n e) F ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h1
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff, support_rename_of_injective (inj_prop_lem_20 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ deg_ne_lem p 1 _
    rw [matrix_linear_eq_lem_11036]
    exact h1 hb
  · rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff, support_rename_of_injective (inj_prop_lem_20 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show deg_ne_lem p 1 _ ≤ k
    rw [matrix_linear_eq_lem_11036]
    exact h2 hb

theorem matrix_linear_le_of_prime_inj_lem {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    submoduleAbsDef_20 p K n k (r ∘ e) ≤ submoduleAbsDef_20 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (primeDef_100 n e) F, matrix_linear_mem_of_inj_lem_4 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem matrix_linear_prop_lem_1472 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (mvpolyPolySuppDef_14 w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, mvpolyPolySuppDef_14, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_334 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ) (x : PolynomialRingsStruct392 Empty Unit s) :
    mvpolyPolyDef_494 (s := s) p n k τ (fun i => i.elim) (mvpolyPolyDef_1040 u) x =
      wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [mvpolyPolyDef_494, wittMvpolyPolyDef_66, relativeLogHeight, mvpolyPolyAbsDef_80, mvpolyPolyDef_1040, matrix_linear_prop_lem_1472]

theorem matrix_linear_eq_of_prime_lem_80 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    mvpolyPolyMvpolyDef_430 p n (mvpolyPolyDef_1040 u) (fun j _ => g j) j () = mvpolyPolyDef_288 p n u g j () := by
  simp [mvpolyPolyMvpolyDef_430, mvpolyPolyDef_288, mvpolyPolyDef_1040]

theorem matrix_linear_prop_of_prime_lem_10 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    mvpolyPolyDef_304 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        mvpolyPolyDef_288 p n (mvpolyPolyDef_1218 (ι := ι) s) g j () := by
  simp [mvpolyPolyDef_304, mvpolyPolyDef_288, mvpolyPolyDef_1218]

end MatrixLinearNs1528

open MatrixLinearNs1528 in
theorem matrix_linear_le_lem_1772 : MatrixLinearNs1528 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := Arithmetic2.E.WittSubspaceNs908.witt_subspace_le_lem_314 Arithmetic2.E.WittSubspaceNs908.matrix_linear_eq_lem_13122 Arithmetic2.E.WittSubspaceNs908.witt_subspace_lt_lem_146
    Arithmetic2.E.WittSubspaceNs908.artin_galois_eq_lem_6574 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mvpolyPolyDef_1040 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [mvpolyPolyDef_1040] using hk) hg A hA
  rw [matrix_linear_eq_of_prime_lem_80] at h1 h2
  rw [matrix_linear_prop_of_prime_lem_10] at h2
  refine ⟨h1, ?_⟩
  have hr : mvpolyPolyDef_494 (s := s) p n k τ (fun i => i.elim) (mvpolyPolyDef_1040 u) =
      wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (matrix_linear_prop_of_mvpoly_poly_lem_334 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := matrix_linear_le_of_prime_inj_lem p (MatrixLinearNs370.AlgClosureLoc6 p) n (Arithmetic2.E.WittSubspaceNs908.polynomialRingsDef_150 k)
      (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
