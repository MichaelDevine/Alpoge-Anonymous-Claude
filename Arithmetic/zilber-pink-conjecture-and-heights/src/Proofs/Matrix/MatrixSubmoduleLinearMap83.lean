import Proofs.Matrix.MatrixDetFinrankEq24

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.L AuxNs1671.MatrixDetNs37 AuxNs6218
open aux_sym_2832 (aux_sym_241 aux_sym_8626 toC auxDef_2505 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def complexDef_132 : Prop := auxDef_9058 fun _ D μ₀ g _ _ 𝔲 e => ∀ U : aux_sym_5898 _, ∀ μ₁ ∈ aux_sym_94 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ aux_decl_221 ℂ x ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 _ ℚ))) → ∃ l, aux_sym_5787 l (e.σ μ₁) ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 ∧
    aux_sym_179 l (e.σ μ₁) = e.σ '' {μ ∈ aux_sym_94 D μ₀ | μ - μ₁ ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 _ ℚ))}

namespace aux_sym_7815
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ ν : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.aux_sym_9779.n) (Fin n) ℚ} {U : aux_sym_5898 n}

def Z : aux_sym_5898 n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem aux_mem_lem_1113 (x y : aux_sym_3583 n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.aux_sym_1028 x).1
  obtain ⟨-, c', q⟩ := (e.aux_sym_1028 y).1
  rw [(e.aux_sym_1028 x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem aux_le_lem_7889 : D.u ≤ Z e := fun s h => by
  have := aux_mem_lem_1113 e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem aux_eq_lem_15351 (φ : ℂ →ₗ[ℚ] ℚ) (μ : aux_sym_3583 n ℂ) (x : aux_sym_3583 n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ aux_decl_221 ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.aux_eq_lem_3564]
  exact funext fun i => aux_eq_lem_12763 φ _ x

variable (a : AuxStruct182)
include a
theorem aux_mem_lem_648 (m : μ ∈ aux_sym_94 D μ₀) (m' : ν ∈ aux_sym_94 D μ₀) : μ - ν ∈ aux_sym_13 (Z e) := aux_lem_3956.2 fun φ j => by
  have k : ∀ μ ∈ aux_sym_94 D μ₀, (2 * I) • aux_sym_822 e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, aux_sym_5555⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • aux_sym_822 e.ρ μ = _ from aux_sym_5555.symm]
    exact (((a.l.aux_sym_8447 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : aux_sym_822 e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← eq_of_linear_map_complex_lem_7]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ aux_sym_94 D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ aux_decl_221 ℂ x ∈ aux_sym_13 U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : aux_sym_8626 (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : aux_sym_5898 n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [aux_sym_5935, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [aux_sym_8511, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, aux_sym_3055, aux_sym_2416, v₀, S₀, aux_sym_9490⟩ := aux_lem_3931 e a (U := N) ⟨m, (aux_lem_3956 (U := N)).2 fun φ x u => aux_eq_lem_15351 φ μ x ▸ aux_lem_3956.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.aux_sym_1008 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.aux_sym_1028 d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (aux_eq_lem_15271 a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.aux_sym_1008 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = aux_sym_241 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = aux_sym_241 0 0 (v + t • v) (S + t • (aux_sym_2832.aux_sym_6869 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (aux_sym_3055 x u)), by simp only [mulVec_add, mulVec_smul, aux_eq_lem_5909, aux_sym_2416, aux_eq_zero_lem_1359]; simp, by
      rw [map_add, map_smul, (e.aux_sym_1028 w).2.2, q, aux_sym_9490, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_9078.aux_sym_2941]) (by simp [aux_sym_9078.aux_sym_2941]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := st (-1) _ h v S q
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := st (-2⁻¹) x x1 _ _ aux_sym_9616
  refine ⟨y, aux_sym_2778, h_step_28263.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans aux_sym_9368⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show aux_sym_2832.aux_sym_6869 v₀ 0 = 0 by simp [aux_sym_2832.aux_sym_6869], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem aux_eq_lem_11933 {m : ℕ} (x y : aux_sym_3583 m ℝ) : aux_sym_135 (x - y) = aux_sym_135 x - aux_sym_135 y := funext fun i => ofReal_sub _ _

theorem aux_sym_3484 (p : ∀ x, B.ρ (P *ᵥ x) = aux_sym_8626 (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ aux_sym_94 D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ aux_decl_221 ℂ x ∈ aux_sym_13 U) (z : U ≤ Z e) :
    aux_sym_5787 (e.aux_sym_6587 U) (e.σ μ) ∧ aux_sym_179 (e.aux_sym_6587 U) (e.σ μ) = e.σ '' {ν ∈ aux_sym_94 D μ₀ | ν - μ ∈ aux_sym_13 U} := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := complex_eq_lem_269 e a p m
  have h1 : ∀ ν ∈ aux_sym_13 U, aux_sym_822 e.ρ ν ∈ aux_sym_2832.aux_sym_13 (e.aux_sym_6587 U).1 := fun ν u =>
    (aux_sym_2832.aux_sym_1764.aux_sym_1381 (U := (e.aux_sym_6587 U).1.toSubmodule)).2 fun φ => by
      rw [eq_of_linear_map_complex_lem_7]; exact (aux_iff_lem_1768 e s).2 ⟨_, aux_lem_3956.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ aux_sym_13 U, aux_sym_3042 ℂ (H e P) *ᵥ ν ∈ aux_sym_13 (e.aux_sym_6587 U).2 := fun ν u => aux_lem_3956.2 fun φ => by
    rw [aux_eq_lem_13155]; exact (aux_eq_lem_12813 e p).ge ⟨_, aux_lem_3956.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.aux_decl_311 x ∈ B.E.X := fun k => (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (aux_iff_lem_1768 e s).1 h; k ▸ (e.aux_sym_1028 x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (aux_iff_lem_1768 e s).1 h
    rw [aux_sym_5336, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (complex_eq_of_linear_map_lem_5 _ x).symm, ← aux_eq_lem_2228]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [aux_eq_lem_12813 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_6952 e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (aux_eq_lem_12813 e p).le h
    rw [← LT.A.aux_lem_1289, eq_of_matrix_lem_759, ← complex_eq_lem_106, aux_sym_5555, aux_sym_8511, smul_mulVec, show aux_sym_135 (aux_sym_8218 ((H e P).mulVecLin x)) = aux_sym_3042 ℂ (H e P) *ᵥ aux_decl_221 ℂ x from
      (funext fun i => ofReal_ratCast _).trans (aux_sym_4256 _ x).symm, ← complex_eq_lem_627 e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, aux_sym_8753⟩ := (Submodule.span_le (p := (aux_sym_13 U).map (aux_sym_822 e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (aux_iff_lem_1768 e s).1 k
      exact ⟨_, aux_sym_3826 u, complex_eq_of_linear_map_lem_5 _ x⟩) ((aux_sym_2832.aux_sym_13 _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_lem_7480 _ (aux_eq_lem_12813 e p ▸ (aux_sym_13 _).smul_mem I⁻¹ (LT.A.aux_lem_1289.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at aux_sym_8753 y2
    rw [sub_eq_iff_eq_add, aux_sym_5336, ← smul_add, ← map_add] at aux_sym_8753
    rw [aux_eq_lem_11933, sub_eq_iff_eq_add, aux_sym_5555, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (aux_lem_31703 e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, aux_sym_10146⟩ := aux_lem_4604 (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((aux_sym_13 U ⊓ LinearMap.ker (aux_sym_822 e.ρ)).map (aux_sym_3042 ℂ e.α).mulVecLin).comap (aux_sym_3042 ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨aux_sym_3826 b, (complex_eq_of_linear_map_lem_5 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (aux_sym_4256 _ d').trans (q ▸ (aux_sym_4256 _ d).symm)⟩)
      (aux_lem_3956.2 fun φ => ⟨aux_lem_3956.1 (sub_mem u1 aux_sym_2778) φ, (aux_eq_lem_13155 φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((aux_eq_lem_78 e a p h.1.1 aux_sym_8753).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.aux_sym_10405.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = aux_sym_3042 ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show aux_sym_3042 ℂ e.α *ᵥ c = aux_sym_3042 ℂ e.α *ᵥ _ from aux_sym_10146, ← mulVec_sub]; congr 1; abel)),
      aux_sym_8753.trans (congrArg _ (show _ = aux_sym_822 e.ρ _ by rw [map_sub, show aux_sym_822 e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := complex_eq_lem_269 e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [aux_sym_7167, aux_sym_5336, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.aux_lem_1289, aux_eq_lem_11933, aux_sym_4350, aux_sym_5555, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem aux_lem_20276 : complexDef_132 := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := aux_eq_lem_1108 e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, aux_mem_lem_1113 e x y⟩
  obtain ⟨h1, h2⟩ := aux_sym_3484 e a p s' m (fun x b => aux_lem_3956.2 fun φ =>
    ⟨(aux_lem_3956 (U := U)).1 (t x b.1) φ, by rw [aux_eq_lem_15351]; exact aux_mem_lem_1113 e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (aux_lem_3956 (U := U)).2 fun φ => (aux_lem_3956.1 h φ).1,
      fun h => aux_lem_3956.2 fun φ => ⟨(aux_lem_3956 (U := U)).1 h φ, aux_lem_3956.1 (aux_mem_lem_648 e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.aux_sym_4960.2 A).1 h
  exact (aux_iff_lem_1768 e s').2 ⟨x, ⟨u b, aux_le_lem_7889 e b⟩, rfl⟩
end aux_sym_7815
end AuxNs1671
