import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq35
import Proofs.Norm.NormLe3
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Galois.GaloisPolyMatrix3
import Proofs.Matrix.MatrixSubmoduleLinearMap110

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs5188
open aux_sym_6671 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.H.AuxNs3977 Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {a : ℂ} {M M' N : aux_sym_5046 D.n ℂ}

theorem aux_eq_lem_7343 (σ : ℂ ≃+* ℂ) (a : ℂ) (M : aux_sym_5046 D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : aux_sym_5046 D.n ℂ := ad D.L ℂ (σ ∘ aux_sym_135 y)
theorem eq_of_ring_hom_complex_lem_17 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (aux_decl_427 D.L (aux_sym_135 y)) = σ I • J D y σ :=
  (aux_eq_lem_7343 σ _ _).trans (congrArg (σ I • ·) (aux_eq_lem_10227 σ.toRingHom (aux_sym_135 y)))
theorem aux_decl_405 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.aux_sym_68 y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [aux_eq_lem_15987, aux_eq_lem_16556, complexDef_523, complexDef_267, aux_eq_lem_7343, map_sub, map_add, map_mul, eq_of_ring_hom_complex_lem_17, map_inv₀, map_ofNat, and_self]
theorem aux_eq_lem_3943 (σ : ℂ ≃+* ℂ) : (aux_sym_255 D y a).map σ = σ a • σ.mapMatrix (D.aux_sym_68 y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.aux_sym_68 y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [aux_sym_255, aux_eq_lem_7343, map_sub, map_add, map_one, map_inv₀]
theorem of_ring_hom_complex_lem_14 {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.aux_sym_68 y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(aux_decl_405 σ).1, (aux_decl_405 σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem aux_sym_35 {x : aux_sym_3583 D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [aux_eq_lem_3943, (aux_decl_405 σ).1, (aux_decl_405 σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def aux_sym_2678 (M : aux_sym_5046 D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem aux_sym_2678.aux_decl_411 (h : aux_sym_2678 D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ exp_of_matrix_complex_lem_15 (p N k)
variable (c : D.aux_sym_3590 y)
include c
theorem of_ring_hom_complex_lem_61 (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) (σ.trans τ.symm ∘ aux_sym_135 y)
  rw [show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from eq_zero_of_ring_hom_complex_lem c _, aux_eq_zero_lem_1359] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [aux_eq_lem_10227, aux_eq_lem_10227, show τ.toRingHom ∘ σ.trans τ.symm ∘ aux_sym_135 y = σ ∘ aux_sym_135 y from funext fun _ => τ.apply_symm_apply _] at this
theorem aux_sym_198 (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : aux_sym_2678 D y ((aux_sym_255 D y a).map σ) ∧
    (aux_sym_255 D y a).map σ * σ.mapMatrix (D.aux_sym_68 y) = σ a • σ.mapMatrix (D.aux_sym_68 y) ∧
    (aux_sym_255 D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (aux_sym_255 D y a).map σ *
      (1 - σ.mapMatrix (D.aux_sym_68 y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.aux_sym_68 y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (aux_lem_30361 (connectedComponentIn_subset _ _ c.1) : AuxNs307 D.L (aux_sym_135 y))
  rw [map_mul, map_mul, eq_of_ring_hom_complex_lem_17] at h
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_8728 h (aux_decl_405 σ).1 (aux_decl_405 σ).2 ((map_ne_zero σ).2 a0)
  rw [aux_eq_lem_3943, ← aux_sym_755]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ aux_sym_135 y, fun N k => by rw [aux_sym_8511, aux_sym_8511]; exact ((k σ).smul_right _).smul_right _,
    by rw [aux_sym_8511, aux_sym_8511]; rfl⟩, e1, e2, aux_sym_7858⟩
theorem aux_sym_2678.aux_lem_586 (h : aux_sym_2678 D y M) (h' : aux_sym_2678 D y M') : Commute M M' := h'.aux_decl_411 fun σ => (h.aux_decl_411 (of_ring_hom_complex_lem_61 c σ)).symm
theorem prod_lem_41 (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : aux_sym_2678 D y (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod :=
  List.prod_induction (aux_sym_2678 D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => aux_sym_5935 Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', aux_sym_5935, exp_add_of_commute _ _ (p' _ fun σ => (p _ (of_ring_hom_complex_lem_61 c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [aux_eq_zero_lem_1359]; exact .zero_right _, by rw [aux_eq_zero_lem_1359, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (aux_sym_198 c a0 σ).1)
theorem aux_sym_2678.aux_sym_273 (h : aux_sym_2678 D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := aux_eq_lem_10227 (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.MatrixSubmoduleNs11.aux_lem_23175, ← complex_eq_lem_106, show aux_sym_135 (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    aux_sym_5935, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← complex_exp_eq_of_matrix_lem_2, ← e, r]
  have := (p _ (of_ring_hom_complex_lem_61 c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, aux_eq_lem_10227, aux_eq_lem_10227, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ aux_sym_135 y = σ ∘ aux_sym_135 y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => aux_mem_lem_2743 rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := of_ring_hom_complex_lem_14 ((prod_lem_41 c a0 l).aux_decl_411 (of_ring_hom_complex_lem_61 c σ))
    obtain ⟨-, e1, e2, aux_sym_7858⟩ := aux_sym_198 c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (aux_mem_lem_1419 (π := 1) p e1 (by rw [v, map_one]) ih x) (aux_mem_lem_1419 q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (aux_mem_lem_1419 (((Commute.one_left _).sub_left p).sub_left q) aux_sym_7858 rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem aux_sym_138 {K : AuxStruct297} [FiniteDimensional ℚ K] [IsGalois ℚ K] (aux_sym_2360 : I ∈ K) (aux_sym_10871 : ∀ i, aux_sym_135 y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (aux_sym_1247 : ∀ τ, τ ∈ l) (aux_sym_5702 : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : aux_sym_5046 D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod := by
  let ι : aux_sym_5046 D.n K →+* aux_sym_5046 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have aux_sym_10448 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have aux_sym_6612 : D.aux_sym_905 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, aux_sym_10871 i⟩, aux_eq_lem_10227 _ _⟩
  have aux_sym_5555 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.aux_sym_68 y ∈ ι.range := neg_mem (aux_sym_10448 _ aux_sym_5555 _ (add_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2)))
  have r2 : D.pm y ∈ ι.range := aux_sym_10448 _ aux_sym_5555 _ (sub_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2))
  obtain ⟨m, hm⟩ : aux_sym_255 D y a ∈ ι.range := add_mem (add_mem (aux_sym_10448 _ aux_sym_5702 _ r1) (aux_sym_10448 _ (inv_mem aux_sym_5702) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (aux_sym_255 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (aux_sym_198 c a0 _).1.aux_lem_586 c (aux_sym_198 c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (aux_sym_1247 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, aux_sym_1247 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem aux_sym_10648 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (gp : aux_sym_10278.auxDef_144) {K : AuxStruct297} [FiniteDimensional ℚ K] [IsGalois ℚ K] (aux_sym_2360 : I ∈ K) (aux_sym_10871 : ∀ i, aux_sym_135 y i ∈ K)
    {O : ValuationSubring ℂ} (aux_sym_5702 : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : aux_sym_5046 D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ aux_sym_7106 D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (aux_sym_1524 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, aux_sym_1247⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := aux_sym_138 c aux_sym_2360 aux_sym_10871 hs l1 aux_sym_1247 (inv_mem aux_sym_5702) i0
  obtain ⟨g', e'⟩ := aux_sym_138 c aux_sym_2360 aux_sym_10871 hs l1 aux_sym_1247 aux_sym_5702 a0
  have mm : ∀ u w : aux_sym_5046 D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', aux_sym_7103.AuxNs4111.aux_sym_6499 (fun σ τ => (aux_sym_198 c a0 σ).1.aux_lem_586 c (aux_sym_198 c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (aux_lem_7313 c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have aux_sym_8753 : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : aux_sym_2962.aux_decl_38 D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : aux_sym_3583 D.n ℝ, (∀ σ, J D y σ *ᵥ aux_sym_135 x = 0) → W.aux_sym_816 (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show aux_sym_135 (W.aux_sym_816 (g * g) x) = aux_sym_135 x from (eq_of_matrix_lem_759 _ x).trans ((congrArg (· *ᵥ aux_sym_135 x) q).trans
      (by rw [← mulVec_mulVec, e, aux_sym_35 h, aux_sym_35 h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (aux_sym_2678 D y) e).mpr (prod_lem_41 c i0 _)).aux_sym_273 c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.aux_sym_1372 (g * g) ∈ W.aux_sym_11009 D := by
    rw [show W.aux_sym_1372 (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have aux_sym_5026 := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv aux_sym_8753,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 aux_sym_8753))).trans (Fintype.card_fin _), rfl, aux_sym_2902.PolyMatrixNs23.aux_lem_29620 (Rat.castHom ℝ) aux_sym_5026.1.2,
      aux_sym_5026.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (aux_sym_8218 z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (aux_sym_135 y)) (aux_sym_135 (aux_sym_8218 z)) j
    rw [show (ad D.L ℂ (aux_sym_135 y)).map σ.toRingHom = J D y σ from aux_eq_lem_10227 σ.toRingHom _, show σ.toRingHom ∘ aux_sym_135 (aux_sym_8218 z) = aux_sym_135 (aux_sym_8218 z) from
      funext fun k => by simp [aux_sym_135, aux_sym_8218], complex_eq_lem_106, ← eq_of_matrix_lem_759, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (eq_zero_of_ring_hom_complex_lem c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine aux_lem_8327 ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact aux_mem_lem_1419 (of_ring_hom_complex_lem_14 (σ := .refl ℂ) ((prod_lem_41 c i0 _).aux_decl_411 (of_ring_hom_complex_lem_61 c _))).2 (aux_sym_198 c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open AuxNs924 K.AuxNs366
variable {R m : ℕ} {z w : ℂ}
theorem aux_le_lem_1089 (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_sym_4865 R)
theorem aux_le_lem_7217 (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (aux_sym_4865 R))
theorem aux_decl_734 {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (aux_sym_4865 R)
theorem aux_sym_378 (b : aux_sym_6058 R) (e : A 1 R = m) {t : ℤ} (h : aux_sym_1701 R z) (h' : aux_sym_1701 R w) (l : |t| ≤ R) : aux_sym_1701 m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  aux_sym_8505 (aux_lem_16060 (aux_sym_8505 h (aux_sym_2349 4 R)) (aux_lem_24486 (aux_lem_17504 l (one_le_two.trans o)) h' o) (o.trans (aux_sym_2349 4 R)))
    ((aux_le_lem_5047 (k := 8) b).trans_eq e)
theorem aux_decl_381 (b : aux_sym_6058 R) (h : aux_sym_1701 R z) : aux_sym_4240 R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (aux_sym_1298 R z h).2.2.2.2.1, fun σ =>
  (aux_sym_1298 R _ ((aux_sym_1298 R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem aux_lem_19261 (b : aux_sym_6058 R) : aux_sym_1701 R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem aux_lem_27739 (h : auxDef_6426 ℝ R y) (i) : aux_sym_1701 R (aux_sym_135 y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : aux_sym_2788 D R) (h : auxDef_6426 ℝ R y) (k : aux_sym_1701 R a) {g : aux_sym_5046 D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod) : AuxNs4330 (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : aux_sym_7035 R.factorial (1 + 1 + 1) (ad D.L ℂ (aux_sym_135 y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .aux_sym_39 ((Fintype.card_fin _).trans_le n') fun k => (aux_decl_381 b (aux_lem_27739 h k)).mul (aux_decl_381 b (aux_lem_17504 (s.2.1.2 k i j) (by omega)))
  have h1 : aux_sym_7035 R.factorial 4 (aux_decl_427 D.L (aux_sym_135 y)) := (aux_sym_7035.smul (aux_decl_381 b (aux_lem_19261 b)) h0 :)
  have h2 := aux_decl_381 b (aux_sym_1298 R _ (aux_lem_17504 (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : aux_sym_7035 R.factorial 15 (D.aux_sym_68 y) := by rw [aux_eq_lem_15987]; exact (aux_sym_7035.smul h2 ((h1.mul n' h1).aux_sym_60 o h1) :)
  have q : aux_sym_7035 R.factorial 15 (D.pm y) := by rw [aux_eq_lem_16556]; exact (aux_sym_7035.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : aux_sym_7035 R.factorial 66 (aux_sym_255 D y a) := (((aux_sym_7035.smul (aux_decl_381 b k) p).add o (aux_sym_7035.smul (aux_decl_381 b (aux_sym_1298 R a k).2.2.1) q)).add o
    ((aux_sym_7035.aux_sym_62.aux_sym_60 o p).aux_sym_60 o q) :)
  have v := aux_sym_7035.aux_decl_100 n' (f := fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := aux_sym_4240.aux_sym_138 (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((aux_decl_734 (aux_le_lem_7217 R) (r.trans (aux_le_lem_1089 R))).trans_eq (aux_eq_lem_9196 1 1 R))
  generalize A 2 R = B at w
  have aux_sym_6643 : 0 < R.factorial ^ d := by positivity
  refine aux_sym_4729.K.AuxNs4807.aux_lem_11460 (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos aux_sym_6643 aux_sym_6643).trans_le w) (Int.natCast_ne_zero.2 aux_sym_6643.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem aux_sym_2316 : auxDef_11969 := fun aux_sym_1524 gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, aux_sym_6058 (A j R) := fun j => le_trans s.1 (aux_le_lem_2368 j R)
  obtain ⟨f, -, ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, -, aux_sym_6603⟩ := aux_sym_4696 R {z | aux_sym_1701 R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := aux_sym_7594 f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have aux_sym_2360 := IntermediateField.subset_adjoin ℚ {z : ℂ | aux_sym_1701 R z} (aux_lem_19261 s.1)
  have aux_sym_10871 := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | aux_sym_1701 R z} (aux_lem_27739 h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | aux_sym_1701 R z} = K at *
  have : NumberField K := {}
  have aux_sym_8706 : ζ ∈ K := aux_sym_2634.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← aux_sym_2634, IntermediateField.adjoin_zero] at aux_sym_2360
    exact (IntermediateField.mem_bot.1 aux_sym_2360).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((aux_le_lem_1089 _).trans_eq (aux_eq_lem_9196 1 1 R))).trans (Nat.self_le_factorial _)
  have aux_sym_1112 : (A 2 R).factorial ≤ A 3 R := (aux_le_lem_7217 _).trans_eq (aux_eq_lem_9196 1 2 R)
  have li := fun z (a : aux_sym_1701 (A 2 R) z) => (aux_sym_1298 _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 aux_sym_1112 li
  have aux_sym_3399 : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, aux_sym_8706⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (aux_sym_1524 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (aux_sym_1298 _ _ ((aux_sym_1298 _ ζ aux_sym_7014).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, aux_sym_8706⟩ = σ ζ from (e ⟨ζ, aux_sym_8706⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := aux_sym_195 aux_sym_3399
  have k : aux_sym_1701 (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using aux_sym_378 (b 3) (aux_eq_lem_9196 1 3 R) (t := -m) (aux_lem_17504 (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (aux_lem_7231 aux_sym_7014 (aux_le_lem_6523 (by norm_num) R)) (by simpa using aux_sym_1112)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := aux_sym_10648 c aux_sym_1524 gp aux_sym_2360 aux_sym_10871 (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, aux_sym_8706⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (aux_sym_3399 (algebraMap K ℂ)))) aux_sym_9003 fun σ ⟨τ, t1, t2⟩ => by
      have a : aux_sym_1701 (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using aux_sym_378 (b 1) (aux_eq_lem_9196 1 1 R) (t := -1) aux_sym_7014 ((aux_sym_1298 _ ζ aux_sym_7014).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact aux_sym_303 aux_sym_9003 (aux_sym_6212 _ (isIntegral_natCast m)) (aux_sym_6212 _ aux_sym_619) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ aux_sym_2634.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (aux_sym_6212 _ (li _ a)) (aux_sym_6212 _ (li _ (aux_sym_1298 _ _ a).2.2.1))
  have sz := fun a (k : aux_sym_1701 (A 4 R) a) g e => aux_sym_4876 (size (aux_sym_9924 s (aux_le_lem_2368 4 R)) (aux_lem_30636 h (aux_le_lem_2368 4 R)) k (g := g) (l := l)
    (l1.trans (aux_sym_6603.1.trans (aux_le_lem_6523 (by norm_num) R))) e) ((aux_eq_lem_9196 2 4 R).trans_le (aux_le_lem_6523 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (aux_sym_1298 _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end aux_sym_4729.aux_sym_6445.AuxNs5188
