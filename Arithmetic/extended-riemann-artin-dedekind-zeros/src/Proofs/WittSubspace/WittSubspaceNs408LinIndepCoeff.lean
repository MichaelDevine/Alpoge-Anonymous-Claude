module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408
namespace WittSubspaceNs544

open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime]

theorem lin_indep_coeff_exists_of_matrix_lem {A σ : Type} [Fintype A] (w : Matrix σ A (WittSubspaceNs46 p)) (hw : IsFrame w) :
    ∃ (i : σ ↪ A) (v : A → A → AlgClosureLoc6 p), LinearIndependent (AlgClosureLoc6 p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → AlgClosureLoc6 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (AlgClosureLoc6 p) r := hw
  have hs : LinearIndepOn (AlgClosureLoc6 p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (AlgClosureLoc6 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → AlgClosureLoc6 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_prop_of_lin_indep_matrix_lem {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittSubspaceNs46 p)) (v : A → A → AlgClosureLoc6 p)
    (core_arithmetic_eq_lem_15176 : LinearIndependent (AlgClosureLoc6 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.constantCoeff : WittSubspaceNs46 p →+* AlgClosureLoc6 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have diff_det_eq_of_matrix_lem_6 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [diff_det_eq_of_matrix_lem_6]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp core_arithmetic_eq_lem_15176)).ne_zero

theorem matrix_det_eq_lem_178 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittSubspaceNs46 p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittSubspaceNs46 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittSubspaceNs46 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittSubspaceNs46 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittSubspaceNs46 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittSubspaceNs46 p))]
  exact hu.mul_val_inv

end WittSubspaceNs544

open WittSubspaceNs544 in
theorem witt_subspace_eq_lem_2222 : WittSubspaceNs544 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, core_arithmetic_eq_lem_15176, hvw⟩ := lin_indep_coeff_exists_of_matrix_lem w hw
  let h : Matrix A A (WittSubspaceNs46 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have artin_galois_le_lem_3434 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [artin_galois_le_lem_3434, hvw]
    · simp [h, hx]
  have hu := det_prop_of_lin_indep_matrix_lem h v core_arithmetic_eq_lem_15176 hres
  exact ⟨i, _, matrix_det_eq_lem_178 h hu, fun α => ⟨rfl, fun l => artin_galois_le_lem_3434 α l⟩⟩

end ArtinDedekindLSeries.WittSubspaceNs408
