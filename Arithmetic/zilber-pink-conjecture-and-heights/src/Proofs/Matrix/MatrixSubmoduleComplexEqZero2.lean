import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Matrix.MatrixSubmoduleLinearMapEq28
import Proofs.Matrix.MatrixSubmoduleLinearMapEq69

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.E
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 aux_sym_4729.K aux_sym_4729.AuxNs924 AuxNs1671.aux_sym_7646
open AuxNs1671.S hiding eq_zero_of_submodule_linear_map_lem_3 aux_sym_7951 aux_lem_6188
open aux_sym_4729 (A aux_sym_1701 AuxStruct114 aux_sym_8270)
variable {s : Sc} {n m : ℕ} {D : aux_sym_2482 n} {L' : MatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : aux_sym_3583 n ℝ}

theorem aux_eq_zero_lem_604 (a : AuxStruct17 D L' α β) (h : AuxNs94 D y) {d : aux_sym_3583 n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (AuxNs49 D ℚ - β * α)ᵀ *ᵥ aux_sym_9261 D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → aux_decl_221 ℝ z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_decl_221 ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (aux_eq_zero_lem_1977 p).1, mulVec_zero, sub_zero] at this
    rw [← aux_eq_lem_13213, aux_sym_4256]
    simpa [dotProduct, AuxNs1671.aux_decl_221] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.aux_sym_7755 (d := aux_decl_221 ℝ d) h (aux_sym_5801 (Rat.castHom ℝ) d0)
    ((aux_sym_4256 α d).trans (funext fun i => by simp [q])) (c D.w (aux_sym_6643 (R := ℚ)) (a.aux_sym_7481 (R := ℚ))) (c d d0 q)) i)
theorem aux_eq_lem_16219 [u : aux_sym_9112 s D.L 0] [aux_sym_8737 ℚ s D.w 0] [aux_sym_2733 s m 0] [aux_sym_8737 ℚ s α 0] [aux_sym_8737 ℚ s β 20] (a : AuxStruct17 D L' α β) (h : AuxNs94 D y) :
    ∃ β', aux_sym_8737 ℚ s β' 50 ∧ AuxStruct17 D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have aux_sym_7755 := @aux_eq_zero_lem_604 _ _ _ _ _ _ _ a h
  have aux_sym_1323 : α * (AuxNs49 D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.aux_eq_lem_9396 (R := ℚ))
  have aux_sym_1492 : AuxNs49 D ℚ * (AuxNs49 D ℚ - β * α) = AuxNs49 D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.aux_sym_3389, aux_eq_lem_10339]
  have aux_sym_4257 : (AuxNs49 D ℚ - β * α)ᵀ * (AuxNs49 D ℚ - β * α)ᵀ = (AuxNs49 D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, aux_sym_1492, Matrix.mul_assoc, aux_sym_1323, Matrix.mul_zero, sub_zero]
  have : aux_sym_8737 ℚ s (AuxNs49 D ℚ - β * α) 24 := ⟨aux_sym_13 s _⟩
  generalize AuxNs49 D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← aux_sym_1492, ← mulVec_mulVec]; exact aux_lem_419 _, by rw [mulVec_mulVec, aux_sym_1323, zero_mulVec]⟩
  obtain ⟨N, _, aux_sym_9620, d⟩ : ∃ N, aux_sym_8737 ℚ s N 30 ∧ Qᵀ * aux_sym_9261 D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * aux_sym_9261 D.L ℚ * Q + (1 - Qᵀ), ⟨aux_sym_13 s _⟩, by linear_combination (norm := noncomm_ring) aux_sym_4257 * (1 - aux_sym_9261 D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (aux_sym_7755 (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, aux_sym_9620, ← mulVec_mulVec, e, mulVec_zero])
  have a' : AuxStruct17 D L' α ((1 - Q * N⁻¹ * Qᵀ * aux_sym_9261 D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, aux_sym_1323, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, aux_sym_1492, a.aux_sym_3389], a.ker, a.hom⟩
  refine ⟨_, ⟨aux_sym_13 s _⟩, a', fun x z => sub_eq_zero.1 (aux_sym_7755 (sub_mem (aux_lem_12509 (j := 0) (k := 0) (a'.aux_mem_lem_1226 x) (a'.aux_mem_lem_1226 z)) (a'.aux_mem_lem_1226 _)) ?_ ?_)⟩
  · rw [← eq_of_matrix_lem_130 α, ← eq_of_matrix_lem_130 (_ * β), mulVec_sub, a'.aux_eq_lem_3631, a'.aux_eq_lem_11462, a'.aux_eq_lem_11462, a'.aux_eq_lem_11462, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← aux_eq_lem_8861, aux_eq_lem_10312, ← eq_of_matrix_lem_130 (_ * β),
      (a.aux_sym_7989 (q0 v).1).1 (q0 v).2 _ (a'.aux_mem_lem_1226 x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * aux_sym_9261 D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * aux_sym_9261 D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(aux_sym_9620 * N⁻¹ + Qᵀ * d) * Qᵀ * aux_sym_9261 D.L ℚ - aux_sym_4257 * aux_sym_9261 D.L ℚ, zero_mulVec]

theorem aux_sym_5928 (x : AuxStruct182) {F : ℕ → ℕ} (γ : AuxStruct114 F) : auxDef_10081 (aux_sym_8270 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨aux_sym_10448, aux_sym_8265, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, aux_sym_6589, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.aux_sym_326 60 ≤ aux_sym_8270 F R := ⟨aux_sym_10768 sd.1, rfl, aux_sym_4136 γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := aux_sym_120 (s := s) aux_sym_10448 le_rfl
  have := u.dim
  have : aux_sym_2733 s B.D.n 0 := ⟨sd.2.1.1⟩
  have : aux_sym_8737 ℚ s e.α 0 := aux_sym_6188 c1
  have : ∀ i, aux_sym_8737 ℚ s (aux_decl_77 e (Pi.single i 1)) 0 := fun i => aux_sym_6188 fun _ _ => c2 i _ _
  have aux_sym_10146 : ∀ z, aux_sym_8737 ℚ s z 56 → ∀ i j, aux_sym_4729.aux_sym_4554 (aux_sym_8270 F s.R) (aux_decl_77 e z i j) := fun z _ i j => by
    have := aux_lem_15454 AuxNs366.aux_sym_1298 (aux_sym_8505 (aux_decl_274 s 60 (q := (∑ k, z k • aux_decl_77 e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : aux_sym_8737 ℚ s (e.α * e.αᵀ) 2 := ⟨aux_sym_13 s _⟩
  have : aux_sym_8737 ℚ s (AuxNs49 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨aux_sym_13 s _⟩
  obtain ⟨β, _, a, hm⟩ := aux_eq_lem_16219 (s := s) (L' := B.D.L) (α := e.α) (β := AuxNs49 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := aux_decl_349 e
    rw [← Matrix.mul_assoc, aux_decl_275 fun _ => (aux_iff_lem_1817 e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, aux_eq_lem_10339], fun _ => aux_iff_lem_1817 e, fun z => (e.aux_sym_1028 z).2.1⟩ h
  have k : ∀ y ∈ aux_sym_7783 D y₀, aux_sym_6220 D y v t ∈ aux_sym_94 D (aux_sym_6220 D y₀ v t) ∧ (e.σ (aux_sym_6220 D y v t)).2 = aux_sym_3042 ℝ e.α *ᵥ y := fun y q => by
    have m := (complex_iff_lem_17 h aux_sym_6589 ht).2 ⟨y, q, v, aux_sym_6589, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((aux_sym_653 e m).2.1.trans (?_ : _ = aux_sym_135 _)) i)⟩
    rw [mulVec_smul, ← a.aux_eq_lem_9396 (R := ℂ), ← mulVec_mulVec, (complex_eq_lem_154 (aux_sym_7783.aux_lem_276 q) aux_sym_6589 ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.aux_sym_7481, eq_of_matrix_lem_759,
      ← eq_of_ring_hom_lem_161 ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.aux_sym_1139 h ((connectedComponentIn_eq (o' ▸ (aux_sym_653 e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have aux_sym_1028 := fun p q => (aux_eq_lem_5168 e x h₀ p q).1.symm
  have aux_sym_10448 : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : aux_sym_3583 k ℚ), ∑ i, c i • aux_decl_77 e (M *ᵥ Pi.single i 1) = aux_decl_77 e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (AuxNs49 D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (aux_lem_419 p) (a.aux_mem_lem_1226 _)
  have aux_sym_7014 : ∀ p, ∀ q ∈ G D ℚ 0, aux_decl_77 e ((AuxNs49 D ℚ - β * e.α) *ᵥ p) * aux_decl_77 e q = aux_decl_77 e q * aux_decl_77 e ((AuxNs49 D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, aux_sym_1028, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, aux_sym_1668, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => aux_decl_77 e (β *ᵥ Pi.single i 1), fun i => aux_decl_77 e ((AuxNs49 D ℚ - β * e.α) *ᵥ Pi.single i 1), aux_sym_10170 μ, aux_sym_2832.aux_sym_358 (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (aux_sym_5602 e x _).2.1, fun _ => (aux_sym_5602 e x _).2.1,
    fun _ => ⟨fun _ => aux_sym_7014 _ _ (a.aux_mem_lem_1226 _), fun _ => aux_sym_7014 _ _ (z0 _)⟩, (aux_sym_653 e m).1.1.2, (((x.G.f.fld_267 g).1 _ (aux_sym_653 e m).1.1.2).2.2.2.2 _).2 (of_linear_map_lem_17 fun φ => ?_)⟩,
    (le_of_add_le_left aux_sym_8265).trans ((s.up (i := 0)).trans l), (aux_sym_5 s _ _).trans l, fun i => aux_sym_10146 _ ⟨aux_sym_13 s _⟩, fun i => aux_sym_10146 _ ⟨aux_sym_13 s _⟩⟩
  · rw [aux_sym_10448] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - aux_sym_8248 D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.aux_mem_lem_1226 c) ((G D ℚ 0).smul_mem _ aux_sym_6643)) ?_)
    · simpa [mulVec_sub, mulVec_smul, aux_sym_7481 e, a.inv] using this
    rintro p (q | q) <;> rw [aux_sym_6328, aux_sym_8511, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (aux_lem_12509 (j := 0) (k := 1) (a.aux_mem_lem_1226 c) q) ((G D ℚ 1).smul_mem (aux_sym_8248 D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((aux_decl_137 e x i).trans ?_) (aux_eq_zero_lem_1253 e i)
      rw [eq_of_matrix_lem_130, ← aux_sym_7835 e x h₀ _ (aux_lem_15571 q).1, o]
      simpa using (aux_eq_lem_11169 x 0 0 0 0 0).symm
    · rw [aux_eq_lem_7754 (aux_sym_9502 h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [aux_sym_1028, hm, ← aux_sym_10448]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : aux_sym_3583 k ℝ) (M : Fin k → aux_sym_9078.AuxNs196 g ℚ), (∑ i, c i • aux_sym_3042 ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => eq_of_matrix_lem_18 φ _ _)
    refine .trans ?_ (eq_of_linear_map_lem_11 (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [aux_sym_10448, aux_sym_10448, ← o, ← aux_sym_7256 e m, aux_eq_lem_13155, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (aux_sym_5409 e x _).1]
end AuxNs5875.E
