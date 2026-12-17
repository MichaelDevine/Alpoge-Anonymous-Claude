import Proofs.Polynomial.PolyMatrixDet96
import Proofs.Matrix.MatrixFinrankSubmoduleLe3
import Proofs.Polynomial.PolyMatrixTraceEqZero3

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R aux_sym_6671.aux_sym_6929
open Algebra (adjoin commute_of_mem_adjoin_self)
open aux_sym_2639 (aux_sym_6650 aux_sym_251)
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ} {S T : aux_sym_6650 n ℂ} {s t : aux_sym_3583 n ℂ} (R : AuxNs2394 L T)

theorem eq_of_matrix_lem_323 {κ : Type} {M N : Matrix κ (Fin n) ℂ} (a : ∀ t ∈ T, M *ᵥ t = N *ᵥ t) (b : ∀ i, M *ᵥ R.z i = N *ᵥ R.z i) : M = N := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, a _ (R.dec y).1, mulVec_sum, mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (aux_eq_lem_4626 R i y).elim fun c k => by rw [k, mulVec_smul, mulVec_smul, b])
theorem sum_eq_zero_of_complex_lem_8 (f : Fin R.m → ℂ) : (∀ t ∈ T, (∑ i, f i • R.π i) *ᵥ t = 0) ∧ ∀ j, (∑ i, f i • R.π i) *ᵥ R.z j = f j • R.z j := by
  exact ⟨fun t m => by simp [sum_mulVec, smul_mulVec, aux_sym_3700 R _ m], fun j => by simp [sum_mulVec, smul_mulVec, aux_eq_lem_9363]⟩
theorem sum_eq_lem_276 (p : s ∈ T) (q : t ∈ T) : aux_decl_12 L s t = ∑ i, R.α i s * R.α i t := by
  have k : ∀ i, (R.π i).trace = 1 := fun i => by
    choose φ h using fun j => aux_eq_lem_4626 R i (Pi.single j 1)
    have e : ∀ a j, R.π i a j = φ j * R.z i a := fun a j => by simpa using congrFun (h j) a
    obtain ⟨a, z : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (aux_ne_zero_lem_548 R i)
    refine mul_right_cancel₀ z (.trans ?_ ((congrFun (R.aux_sym_3763 i).2.1 a).trans (one_mul _).symm))
    simp only [trace, diag_apply, mulVec, dotProduct, e, Finset.sum_mul, mul_right_comm]
  rw [aux_decl_12, trace_eq_lem_82, eq_of_matrix_lem_323 R (M := ad L ℂ s * ad L ℂ t) (N := ∑ i, (R.α i s * R.α i t) • R.π i) (fun y m => by
    rw [← mulVec_mulVec, (R.aux_sym_7358 t q).1 y m, mulVec_zero, (sum_eq_zero_of_complex_lem_8 R _).1 y m]) fun j => by
    rw [← mulVec_mulVec, ((R.aux_sym_7358 t q).2 j).1, mulVec_smul, ((R.aux_sym_7358 s p).2 j).1, smul_smul, mul_comm,
      (sum_eq_zero_of_complex_lem_8 R fun i => R.α i s * R.α i t).2]]
  simp [trace_sum, k]
theorem aux_sym_2600 : R.m ≤ n := by
  have : LinearIndependent ℂ R.z := Fintype.linearIndependent_iff.2 fun g h i => by
    simpa [mulVec_sum, mulVec_smul, aux_eq_lem_9363, aux_ne_zero_lem_548 R i] using congrArg (R.π i *ᵥ ·) h
  simpa using this.fintype_card_le_finrank
theorem aux_sym_10991 (p : s ∈ T) (ψ : ℂ → ℂ) (h : ψ 0 = 0) (k : ∀ μ, ψ μ * ψ μ = ψ μ) : ∑ i, ψ (R.α i s) • R.π i ∈ adjoin ℂ {ad L ℂ s} ∧
    (∑ i, ψ (R.α i s) • R.π i) * ∑ i, ψ (R.α i s) • R.π i = ∑ i, ψ (R.α i s) • R.π i := by
  obtain ⟨M, m, a⟩ := aux_lem_24774 (ad L ℂ s) ψ
  obtain ⟨b, c⟩ := sum_eq_zero_of_complex_lem_8 R fun i => ψ (R.α i s)
  exact ⟨Set.mem_of_eq_of_mem (eq_of_matrix_lem_323 R (fun t q => by rw [b t q, a 0 t (((R.aux_sym_7358 s p).1 t q).trans (zero_smul ℂ t).symm), h, zero_smul])
    fun j => (c j).trans (a _ _ ((R.aux_sym_7358 s p).2 j).1).symm) m, eq_of_matrix_lem_323 R (fun t q => by rw [← mulVec_mulVec, b t q, mulVec_zero])
      fun j => by rw [← mulVec_mulVec, c, mulVec_smul, c, smul_smul, k]⟩

section
variable {v : Val ℂ} {ι κ μ : Type}
theorem aux_sym_2279 (k : ℤ) : v.ν k ≤ 1 := by
  exact intCast_mem (⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩,
    fun a b => (v.aux_sym_2268 _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩, fun a => (v.ν.map_neg _).trans_le a⟩ : Subring ℂ) k
theorem aux_sym_7392 {A : Matrix ι κ ℂ} (a : aux_sym_8736 v 1 A) (k : ℤ) : aux_sym_8736 v 1 ((k : ℂ) • A) := by
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (aux_sym_2279 k) (v.ν.nonneg _) (a i j))
theorem aux_decl_389 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : aux_sym_8736 v 1 A) (b : aux_sym_8736 v 1 B) : aux_sym_8736 v 1 (A * B) := by
  exact one_mul (1 : ℝ) ▸ a.mul b zero_le_one zero_le_one
theorem aux_sym_3150 {d : ℕ} {i : Fin R.m} (h : subalgebraComplexDef_5 v d (adjoin ℂ {ad L ℂ (R.c i)})) (l : Fin n) :
    v.ν (d * aux_decl_12 L (R.c i) (Pi.single l 1)) ≤ 1 := by
  classical
  have p := aux_mem_lem_2639 R i
  have e : ad L ℂ (R.c i) = ∑ k ∈ (Finset.univ.image (R.A i)).erase 0, (k : ℂ) •
      ∑ j, (if R.α j (R.c i) = k then 1 else 0 : ℂ) • R.π j := eq_of_matrix_lem_323 R (fun t q => by
    rw [sum_mulVec]
    simp only [(R.aux_sym_7358 _ p).1 t q, smul_mulVec, (sum_eq_zero_of_complex_lem_8 R _).1 t q, smul_zero, Finset.sum_const_zero])
    fun j => by
      rw [sum_mulVec]
      simp only [((R.aux_sym_7358 _ p).2 j).1, smul_mulVec, (sum_eq_zero_of_complex_lem_8 R _).2, aux_eq_lem_1046, Int.cast_inj]
      by_cases z : R.A i j = 0 <;> simp [z]
  rw [aux_decl_12, trace_eq_lem_82, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc]
  refine aux_le_lem_93 _ zero_le_one fun a _ => aux_decl_389 (fun a b => ?_) (fun a b => ?_) a a
  · rw [e, Finset.smul_sum, Matrix.sum_apply]
    refine aux_le_lem_93 _ zero_le_one fun k m => ?_
    obtain ⟨x, y⟩ := aux_sym_10991 R p (fun μ => if μ = k then 1 else 0) (if_neg (Int.cast_ne_zero.2 (Finset.ne_of_mem_erase m)).symm)
      fun μ => by split_ifs <;> simp
    rw [smul_comm]
    exact aux_sym_7392 (h _ x y) k a b
  · rw [show ad L ℂ (Pi.single l 1) a b = (L.c l a b : ℤ) by simp [ad, Pi.single_apply]]
    exact aux_sym_2279 _

variable (σ : aux_sym_5784 L S) (aux_sym_9551 : aux_sym_1158 L e S) (z : ∀ b, (∀ t ∈ S ⊓ T, ad L ℂ t *ᵥ b = 0) → b ∈ S ⊔ aux_sym_10149 L S)
include σ aux_sym_9551
theorem aux_sym_4538 (m : s ∈ aux_sym_10149 L S) : e *ᵥ s = 0 := by
  exact σ.aux_sym_115 fun y => (aux_sym_9551.2.1 s y).trans (σ.aux_sym_5201 s (complex_iff_lem_39.1 m) _ (aux_sym_9551.le y))
theorem aux_decl_427 : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a := by
  exact fun a h => aux_sym_9551.aux_sym_1126 σ (σ.sub a (aux_sym_9551.aux_sym_208.2 h))
include z R
theorem complex_eq_lem_2 : ∀ t ∈ T, ad L ℂ t * e = e * ad L ℂ t := by
  intro t m
  obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (z t fun u k => (R.aux_sym_7358 u k.2).1 t m)
  exact aux_sym_9551.aux_sym_1126 σ fun w k => by rw [aux_sym_5935, add_mulVec, aux_eq_zero_lem_1820 (complex_iff_lem_39.1 q w k), add_zero]; exact σ.sub y p w k
theorem aux_sym_7793 : ∃ s ∈ S ⊓ T, ∃ ρ ∈ adjoin ℂ {ad L ℂ s}, ρ * ρ = ρ ∧ (∀ t ∈ T, ρ *ᵥ t = 0) ∧ ∀ j, ρ *ᵥ R.z j = e *ᵥ R.z j := by
  classical
  have c : ∀ i, e *ᵥ R.z i = R.z i → R.c i ∈ S ⊓ T := fun i h => ⟨aux_sym_9551.aux_sym_208.2 (aux_eq_lem_15537 R aux_sym_9551.1 (aux_decl_427 σ aux_sym_9551) (complex_eq_lem_2 R σ aux_sym_9551 z) h), aux_mem_lem_2639 R i⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S ⊓ T)
    (fun p : {i // e *ᵥ R.z i = R.z i} × Option {j // e *ᵥ R.z j = 0} => R.α p.1 - p.2.elim 0 fun j => R.α j) (by
      rintro ⟨⟨i, h⟩, _ | ⟨j, k⟩⟩
      · exact ⟨_, c i h, by simp [aux_eq_lem_7623]⟩
      by_contra q
      replace q : ∀ t ∈ S ⊓ T, R.α i t = R.α j t := fun t m => by_contra fun u => q ⟨t, m, sub_ne_zero.2 u⟩
      have f := aux_eq_lem_6969 R aux_sym_9551.1 (aux_decl_427 σ aux_sym_9551) (complex_eq_lem_2 R σ aux_sym_9551 z) h
      obtain ⟨y, p, w, o, u⟩ := Submodule.mem_sup.1 (z (ad L ℂ (R.z (R.aux_sym_6568 i)) *ᵥ R.z j) fun t m => by
        rw [aux_sym_211, ((R.aux_sym_7358 t m.2).2 _).1, ((R.aux_sym_7358 t m.2).2 _).1, ((R.aux_sym_7358 t m.2).2 _).2, q t m, aux_sym_8511, smul_mulVec, mulVec_smul,
          neg_smul, neg_add_cancel])
      have := congrArg (e *ᵥ ·) u
      simp only [mulVec_add, aux_sym_4538 σ aux_sym_9551 o, aux_sym_9551.aux_sym_208.1 p, ← aux_eq_lem_15838 (aux_decl_427 σ aux_sym_9551 _ f), k, mulVec_zero, add_zero] at this
      rw [this, zero_add] at u
      refine aux_lem_33074 (aux_eq_lem_3352 R i).1 (aux_eq_lem_3352 R i).2.1 (aux_ne_zero_lem_548 R j) 2 (by rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 j).1, ← q _ (c i h), aux_eq_lem_7623])
        (aux_eq_zero_lem_1496 σ (u ▸ o) fun x r => by rw [aux_decl_12, aux_eq_lem_8861, complex_iff_lem_39.1 r _ (aux_sym_9551.aux_sym_208.2 f), mulVec_zero, dotProduct_zero, neg_zero]) fun l => ?_
      norm_cast
      positivity)
  obtain ⟨x, y⟩ := aux_sym_10991 R m.2 (fun μ => if ∃ i, e *ᵥ R.z i = R.z i ∧ R.α i s = μ then 1 else 0)
    (if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, none) ((sub_zero _).trans q)) fun μ => by split_ifs <;> simp
  refine ⟨s, m, _, x, y, (sum_eq_zero_of_complex_lem_8 R _).1, fun j => ((sum_eq_zero_of_complex_lem_8 R _).2 j).trans ?_⟩
  obtain k | k := aux_sym_3177 R aux_sym_9551.1 (complex_eq_lem_2 R σ aux_sym_9551 z) j
  · rw [if_pos ⟨j, k, rfl⟩, one_smul, k]
  · rw [if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, some ⟨j, k⟩) (sub_eq_zero.2 q), zero_smul, k]
theorem aux_sym_110 (m : s ∈ S ⊓ T) (h : ∀ i, e *ᵥ R.z i = R.z i → aux_decl_12 L (R.c i) s = 0) : s = 0 := by
  have k : ∀ i, ∀ t ∈ T, aux_decl_12 L (R.c i) t = R.α i t * aux_decl_12 L (R.z (R.aux_sym_6568 i)) (R.z i) := fun i t p => by
    rw [aux_decl_12, AuxNs2394.c, aux_eq_lem_8861, aux_eq_lem_10312, ((R.aux_sym_7358 t p).2 i).1, mulVec_neg, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have : ad L ℂ s * e = 0 := eq_of_matrix_lem_323 R (fun t p => by
    rw [← mulVec_mulVec, (R.aux_sym_7358 s m.2).1 _ (aux_sym_3887 R (complex_eq_lem_2 R σ aux_sym_9551 z) p), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain q | q := aux_sym_3177 R aux_sym_9551.1 (complex_eq_lem_2 R σ aux_sym_9551 z) i
      · rw [q, ((R.aux_sym_7358 s m.2).2 i).1, (mul_eq_zero.1 ((k i s m.2).symm.trans (h i q))).resolve_right fun u => ?_, zero_smul]
        have := (sum_eq_lem_276 R (aux_mem_lem_2639 R i) (aux_mem_lem_2639 R i)).symm.trans (k i _ (aux_mem_lem_2639 R i))
        simp only [u, mul_zero, aux_eq_lem_1046] at this
        norm_cast at this
        simpa [aux_eq_lem_5987] using (Finset.sum_mul_self_eq_zero_iff _ _).1 this i (Finset.mem_univ i)
      · rw [q, mulVec_zero]
  exact σ.aux_sym_3183 m.1 (σ.aux_sym_5201 s fun a p => aux_eq_zero_lem_1820 (by rw [← aux_sym_9551.aux_sym_208.1 p, mulVec_mulVec, this, zero_mulVec]))
theorem aux_lem_19481 {d : ℕ} (h : ∀ t ∈ S ⊓ T, subalgebraComplexDef_5 v d (adjoin ℂ {ad L ℂ t})) :
    aux_sym_8736 v 1 ((((n.factorial * (n * (n * n) + 1) ^ n).factorial * (aux_sym_9261 L ℤ).det.natAbs * d ^ 2 : ℕ) : ℂ) • e) := by
  classical
  obtain ⟨s, m, ρ, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_sym_7793 R σ aux_sym_9551 z
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ fun i : {i // e *ᵥ R.z i = R.z i} => R.c i
  have := Fintype.ofInjective a a1
  have cs : ∀ p, R.c (a p) ∈ S ⊓ T := fun p => ⟨aux_sym_9551.aux_sym_208.2 (aux_eq_lem_15537 R aux_sym_9551.1 (aux_decl_427 σ aux_sym_9551) (complex_eq_lem_2 R σ aux_sym_9551 z) (a p).2), aux_mem_lem_2639 R _⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix κ κ ℤ, ∀ p q, G p q = ∑ j, R.A (a p) j * R.A (a q) j := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : Matrix κ (Fin n) ℂ, (∀ u, Hᵀ *ᵥ u = ∑ p, u p • R.c (a p)) ∧
      ∀ x p, ((H * aux_sym_9261 L ℂ) *ᵥ x) p = aux_decl_12 L (R.c (a p)) x := ⟨of fun p => R.c (a p), fun u => funext fun l => by
    simp [mulVec, dotProduct, mul_comm], fun x p => congrFun (mulVec_mulVec x _ _).symm p⟩
  have h3 : ∀ u, (H * aux_sym_9261 L ℂ) *ᵥ Hᵀ *ᵥ u = (Int.castRingHom ℂ).mapMatrix G *ᵥ u := fun u => funext fun p => by
    simp only [h2, h1, aux_decl_12, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, sum_eq_lem_276 R (cs _).2 (cs _).2, aux_eq_lem_1046]
    simp [mulVec, dotProduct, g, mul_comm]
  have h4 : ∀ u, Hᵀ *ᵥ u ∈ S ⊓ T := fun u => h1 u ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (cs p)
  have k : ∀ w ∈ S ⊓ T, (H * aux_sym_9261 L ℂ) *ᵥ w = 0 → w = 0 := fun w p q => aux_sym_110 R σ aux_sym_9551 z p fun i o =>
    (Submodule.span_le (p := LinearMap.ker ((aux_sym_5781 L).flip w))).2 (Set.range_subset_iff.2 fun l => (h2 w l).symm.trans (congrFun q l))
      (a2.ge (Submodule.subset_span ⟨⟨i, o⟩, rfl⟩))
  have aux_sym_6713 : G.det ≠ 0 := fun q => by
    obtain ⟨u, u0, u1⟩ := exists_mulVec_eq_zero_iff.2 (((Int.castRingHom ℂ).map_det G).symm.trans (by rw [q, map_zero]))
    exact u0 (funext (Fintype.linearIndependent_iff.1 a3 u ((h1 u).symm.trans (k _ (h4 u) ((h3 u).trans u1)))))
  have id : (G.det : ℂ) • e = (G.det : ℂ) • ρ + Hᵀ * ((Int.castRingHom ℂ).mapMatrix G.adjugate * (H * aux_sym_9261 L ℂ)) := eq_of_matrix_lem_323 R (fun t p => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, aux_sym_1252 t p, smul_zero, zero_add, ← mulVec_mulVec, ← sub_eq_zero]
    refine k _ (sub_mem (Submodule.smul_mem _ _ ⟨aux_sym_9551.le t, aux_sym_3887 R (complex_eq_lem_2 R σ aux_sym_9551 z) p⟩) (h4 _)) ?_
    rw [mulVec_sub, h3, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul, sub_eq_zero]
    exact congrArg _ (funext fun q => by rw [h2, h2, ← aux_sym_9551.2.1, aux_sym_9551.aux_sym_208.1 (cs q).1])) fun j => by
      rw [add_mulVec, smul_mulVec, smul_mulVec, aux_sym_8663, ← mulVec_mulVec, ← mulVec_mulVec, show (H * aux_sym_9261 L ℂ) *ᵥ R.z j = 0 from
        funext fun q => (h2 _ q).trans (mul_left_cancel₀ two_ne_zero (by
          rw [← aux_eq_lem_7623 R j, ← smul_eq_mul, aux_decl_12, ← dotProduct_smul, ← mulVec_smul, ← ((R.aux_sym_7358 _ (aux_mem_lem_2639 R j)).2 j).1, ← neg_inj,
            ← aux_eq_lem_8861, (R.aux_sym_7358 _ (aux_mem_lem_2639 R j)).1 _ (cs q).2]
          simp)), mulVec_zero, mulVec_zero, add_zero]
  have y : aux_sym_8736 v 1 ((d : ℂ) • (H * aux_sym_9261 L ℂ)) := fun p l => by
    simpa [← h2] using aux_sym_3150 R (h _ (cs p)) l
  obtain ⟨q, hq⟩ : G.det * (aux_sym_9261 L ℤ).det ∣ ((n.factorial * (n * (n * n) + 1) ^ n).factorial * (aux_sym_9261 L ℤ).det.natAbs : ℕ) := by
    rw [Nat.cast_mul]
    refine mul_dvd_mul (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 aux_sym_6713) ?_)))
      (Int.dvd_natAbs.2 dvd_rfl)
    have c : Fintype.card κ ≤ n := a3.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ)
    have := det_le (A := G) (abv := AbsoluteValue.abs) (x := (n * (n * n) + 1 : ℕ)) fun p q => by
      rw [g]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (n * n : ℤ) fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul ((R.co _).2.2 j).2 ((R.co _).2.2 j).2 (abs_nonneg _) n.cast_nonneg))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (aux_sym_2600 R)).trans (Nat.le_succ _)
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul (Nat.factorial_le c) (Nat.pow_le_pow_right (Nat.succ_pos _) c))
  have u : (Int.castRingHom ℂ).mapMatrix (aux_sym_9261 L ℤ).adjugate * (H * aux_sym_9261 L ℂ)ᵀ = ((aux_sym_9261 L ℤ).det : ℂ) • Hᵀ := by
    rw [transpose_mul, show (aux_sym_9261 L ℂ)ᵀ = (Int.castRingHom ℂ).mapMatrix (aux_sym_9261 L ℤ) from aux_lem_10768 fun a b => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, aux_eq_lem_3627]; rfl, ← Matrix.mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.one_mul]
  convert aux_sym_7392 ((aux_sym_7392 (h s m ρ r1 r2) (G.det * (aux_sym_9261 L ℤ).det * d)).add (aux_decl_389 (aux_decl_389 (A := (Int.castRingHom ℂ).mapMatrix (aux_sym_9261 L ℤ).adjugate)
    (B := ((d : ℂ) • (H * aux_sym_9261 L ℂ))ᵀ) (fun _ _ => aux_sym_2279 _) fun i j => y j i) (aux_decl_389 (A := (Int.castRingHom ℂ).mapMatrix G.adjugate)
      (fun _ _ => aux_sym_2279 _) y))) q using 1
  rw [Nat.cast_mul, ← Int.cast_natCast, hq, transpose_smul, Matrix.mul_smul, u, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← sub_eq_iff_eq_add'.2 id]
  push_cast
  module
end

theorem aux_sym_3763 (aux_sym_5655 : F.AuxNs5713) : auxDef_3040 := by
  refine fun D => ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (aux_sym_9261 D.L ℤ).det.natAbs, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P aux_sym_1530 aux_sym_1372 aux_sym_5923 id p => ?_⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_lem_5220 aux_sym_5655 D U y a aux_sym_1530 aux_sym_1372 aux_sym_5923
  have σ := aux_lem_3347 aux_sym_1530.1 ((aux_sym_5655 D _ y).2 aux_sym_1530).2.1.ge
  obtain ⟨e, aux_sym_9551 : aux_sym_1158 D.L e _⟩ := proj (M := aux_sym_13 (aux_sym_251 D U)) fun w => σ.aux_sym_3183
  obtain ⟨T, t1, t2⟩ := aux_decl_511 D.mem (aux_lem_7463 aux_sym_5923.2.1)
  obtain ⟨R⟩ := aux_lem_25891 _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := aux_lem_19481 R σ aux_sym_9551 (fun b h => sup_le_sup inf_le_left aux_lem_12789.le (aux_sym_619 b fun s m => h s ⟨m.1, t2 (aux_iff_lem_794.2 fun t q =>
    Set.mem_of_eq_of_mem (aux_sym_7014 t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (aux_sym_5923.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, aux_decl_12 D.L (aux_sym_5937 _ a) (aux_sym_5937 _ b) = (a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [aux_sym_5937, aux_sym_9261, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.aux_sym_3183 (sub_mem (Submodule.smul_mem _ (N : ℂ) (aux_sym_9551.le (aux_sym_5937 _ (aux_sym_7755 (Pi.single j 1))))) (aux_lem_15541 p1))
      ((aux_lem_4604 (S := LinearMap.ker (aux_sym_5781 D.L _))).2 fun x m => show aux_decl_12 D.L _ _ = 0 by
        rw [← aux_sym_9551.aux_sym_208.1 (aux_lem_15541 p1), ← mulVec_smul, ← mulVec_sub, aux_sym_9551.2.1, aux_sym_9551.aux_sym_208.1 (aux_lem_15541 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [aux_sym_5937, aux_sym_7755, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))

theorem aux_decl_110 (B : aux_sym_5046 n ℂ) (ψ : ℂ → ℂ) (h : ∀ μ, ψ μ = 0 ∨ ψ μ = 1) : ∃ π ∈ adjoin ℂ {B}, π * π = π ∧ aux_sym_8442 B π ψ := by
  obtain ⟨M, m, a⟩ := aux_lem_24774 B ψ
  have c := (commute_of_mem_adjoin_self m).symm
  obtain ⟨k, hk⟩ := aux_lem_6418 (A := M - M ^ 2) fun μ t => by
    obtain ⟨w, aux_sym_6643, p, χ, q⟩ := complex_ne_zero_lem_88 (c.sub_left (c.pow_left 2)) t
    rw [sub_mulVec, pow_two, ← mulVec_mulVec, a χ w q, mulVec_smul, a χ w q] at p
    rcases h χ with r | r <;> simpa [r, aux_sym_6643] using p.symm
  refine ⟨_, aux_mem_lem_1535 m (Polynomial.aeval_mem_adjoin_singleton ℂ (p := 1 - (1 - .X ^ (k + 1)) ^ (k + 1)) M), ?_, fun μ w q =>
    (aux_sym_5461 M _ _ w (a μ w q)).trans (by rcases h μ with r | r <;> simp [r])⟩
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact isIdempotentElem_one_sub_one_sub_pow_pow M _ (by rw [pow_succ, hk, zero_mul])
theorem aux_sym_3681 : auxDef_11946 := by
  classical
  intro n n' L L' T R e e' ψ δ 𝒜 _ ⟨⟨e1, _, e2, _⟩, _, p1, _, p2⟩ h hm π m i
  obtain ⟨f, hf⟩ := aux_exists_lem_476 m
  have c := fun s k => (h s k).1
  choose χ hχ using fun j => aux_eq_lem_12617 R j (y := δ *ᵥ R.z j) fun s k => by
    conv_lhs => rw [← (h s k).2.1, ← aux_sym_10576.aux_sym_1028 hm, ((R.aux_sym_7358 s k).2 j).1, mulVec_smul]
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Fin R.m × Option (Fin R.m) // p.2 ≠ some p.1} => R.α p.1.1 - p.1.2.elim 0 R.α) (by
      rintro ⟨⟨j, _ | l⟩, k⟩
      · simpa using aux_ne_zero_lem_814 R j
      · simpa [sub_ne_zero] using aux_ne_lem_59 R j l fun q => k (congrArg _ q.symm))
  have q : ψ * ad L ℂ b = ad L' ℂ (ψ *ᵥ b) * ψ := by
    conv_lhs => rw [← p1, Matrix.mul_assoc, ← c b aux_sym_8407, show ad L ℂ b * e = ad L ℂ (e *ᵥ b) * e from eq_of_matrix_lem_323 R (fun t k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (R.aux_sym_7358 b aux_sym_8407).1 _ (aux_sym_3887 R c k), (R.aux_sym_7358 _ (aux_sym_3887 R c aux_sym_8407)).1 _ (aux_sym_3887 R c k)]) fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        obtain k | k := aux_sym_3177 R e1 c j
        · rw [k, ((R.aux_sym_7358 b aux_sym_8407).2 j).1, ((R.aux_sym_7358 _ (aux_sym_3887 R c aux_sym_8407)).2 j).1, aux_eq_lem_8627 R e2 c k aux_sym_8407]
        · rw [k, mulVec_zero, mulVec_zero], ← Matrix.mul_assoc, p2, Matrix.mul_assoc, p1]
  obtain ⟨π', a1, a2, a3⟩ := aux_decl_110 (ad L' ℂ (ψ *ᵥ b)) (fun μ => if μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1 then 1 else 0)
    fun μ => by split_ifs <;> simp
  have k : ∀ (μ ν : ℂ) w, ad L ℂ b *ᵥ w = μ • w → δ *ᵥ w = ν • w → ((μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1) ↔ f ν = 1) →
      (ψ * π) *ᵥ w = (π' * ψ) *ᵥ w := fun μ ν w x y o => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a3 μ _ (by rw [mulVec_mulVec, ← q, ← mulVec_mulVec, x, mulVec_smul]), ← mulVec_smul]
    simp only [o]
    split_ifs with u
    · rw [hf ν w y, u]
    · refine congrArg _ (((smul_eq_zero.1 (?_ : (f ν - 1) • π *ᵥ w = 0)).resolve_left (sub_ne_zero.2 u)).trans (zero_smul _ _).symm)
      rw [sub_smul, one_smul, ← mulVec_smul, ← hf ν w y, mulVec_mulVec, i, sub_self]
  refine ⟨π', Algebra.adjoin_le (Set.singleton_subset_iff.2 (h b aux_sym_8407).2.2) a1, a2, eq_of_matrix_lem_323 R (fun t o => k 0 1 t
    (((R.aux_sym_7358 b aux_sym_8407).1 t o).trans (zero_smul ℂ t).symm) ((h t o).2.1.trans (one_smul ℂ t).symm) ⟨fun u => u.elim And.right
      fun ⟨j, x, _⟩ => (aux_sym_6691 ⟨(j, none), nofun⟩ ((sub_zero _).trans x)).elim, fun u => .inl ⟨rfl, u⟩⟩) fun j => k _ _ _
    ((R.aux_sym_7358 b aux_sym_8407).2 j).1 (hχ j) ⟨fun u => u.elim (fun x => (aux_sym_6691 ⟨(j, none), nofun⟩ ((sub_zero _).trans x.1)).elim) fun ⟨l, x, y⟩ =>
      by_contra fun r => aux_sym_6691 ⟨(l, some j), fun t => r (Option.some.inj t ▸ y)⟩ (sub_eq_zero.2 x), fun u => .inr ⟨j, rfl, u⟩⟩⟩

end aux_sym_6671.aux_sym_3065.aux_sym_10729
