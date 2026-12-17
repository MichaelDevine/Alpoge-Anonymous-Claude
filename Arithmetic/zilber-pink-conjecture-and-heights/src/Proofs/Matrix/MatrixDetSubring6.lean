import Proofs.Matrix.MatrixSubringComplexMem
import Proofs.Matrix.MatrixDetLinearMapLe10
import Proofs.Complex.DetComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1203
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938)
open AuxNs4961 (aux_sym_151 aux_sym_2745 aux_sym_9569 aux_sym_255 aux_sym_3081)
variable {F : ℕ → ℕ} {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : aux_sym_5046 D.n ℤ}

theorem aux_sym_3763 (p : φᵀ * aux_sym_9261 D.L ℚ * (φ * ψ) = φᵀ * aux_sym_9261 D.L ℚ) (aux_sym_3759 : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : aux_sym_5527 D.n}
    (a : auxDef_4889 D.L D.y₀ η) : D.AuxNs244 ((aux_sym_5375 φ).map (aux_sym_3395 η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨aux_sym_3759, fun x => by
  rw [show aux_sym_7755 ((η.1 * v * η⁻¹.1) *ᵥ x) = (aux_sym_3395 η * (N : ℚ) • (φ * ψ) * aux_sym_3395 η⁻¹) *ᵥ aux_sym_7755 x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ aux_sym_3395 η⁻¹ *ᵥ aux_sym_7755 x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact aux_sym_8686 (aux_sym_529 η).1 (aux_eq_lem_15457 a) aux_eq_lem_13520 p _ _ w⟩

theorem aux_sym_1265 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6806 : aux_sym_8323) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (red : aux_sym_6671.auxDef_12687) (aux_sym_7538 : aux_sym_6671.F.auxDef_3095) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
    (fg : aux_sym_6529.auxDef_7921) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (g : AuxStruct114 F) (aux_sym_3555 : auxDef_12687 F) : auxDef_6276 F := fun H D φ R aux_sym_4181 h_step_31792 s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := aux_lem_30637 s' s b
  obtain ⟨j, aux_sym_3336, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := complex_ne_zero_of_matrix_lem_13 cn aux_sym_6806 aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6529.AuxNs2140.aux_sym_6000 D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans h_step_31792.2.1.1
  generalize D.n / H.n = e at h e0 aux_sym_7167 aux_sym_4350 aux_sym_725 e1
  have n0 : (aux_sym_9261 H.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_7 (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (aux_sym_9261 H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := aux_lem_969 sq
  obtain ⟨ψ, i, p, hd⟩ := eq_of_matrix_det_lem_64 (κ := aux_sym_9261 D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show aux_sym_4062 _ = aux_sym_4062 _ by
    have k : ∀ D : AuxStruct54, aux_sym_4062 ((aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℚ)) = aux_sym_9261 D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [aux_eq_lem_15563, aux_eq_lem_15563, k]
    exact h.aux_sym_9261.trans (by rw [← k]; ext; simp [aux_sym_4062]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (aux_sym_10656 g _)
  have t0 := (aux_sym_10656 g R).trans t2
  have aux_sym_8675 : aux_sym_6058 (F (F B)) := aux_sym_4181.1.trans t0
  have h_step_52365 := (toF g (AuxNs4961.det_le_lem_20 aux_sym_4181.1 ⟨aux_sym_4181.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_4181.2.1.2 i k m))⟩)).trans t2
  have aux_sym_1323 : R.factorial ≤ F (F B) := (toF g (j := 1) (aux_sym_3081 aux_sym_4181.1 (j := 0) le_rfl)).trans t2
  have aux_sym_10678 : e * (aux_sym_9261 H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    aux_sym_255 aux_sym_8675 (aux_sym_255 aux_sym_8675 (aux_sym_255 aux_sym_8675 (aux_sym_151 (e1.trans t0)) (aux_sym_9569 aux_sym_8675 (j := 0) h_step_52365 (aux_sym_2745 aux_sym_8675 (by omega)))) (aux_sym_151 aux_sym_1323)) (aux_sym_151 aux_sym_1323)
  have aux_sym_3759 := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (aux_sym_9261 H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd aux_sym_3759 aux_sym_10678
  generalize R.factorial = q at hq aux_sym_3759 aux_sym_10678
  choose v aux_sym_6589 using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace aux_sym_6589 : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (aux_sym_6589 a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (AuxNs4961.ad aux_sym_8675 (aux_sym_255 aux_sym_8675 (aux_sym_2745 aux_sym_8675 (by omega))
    (aux_sym_255 aux_sym_8675 (aux_sym_151 (g.mono t1)) (aux_sym_9569 aux_sym_8675 aux_sym_10678 (aux_sym_2745 aux_sym_8675 (by omega))))) (aux_sym_2745 aux_sym_8675 (by omega)))
  have aux_sym_1090 : M * L * (d * q) ≤ A 10 (F (F B)) := aux_sym_255 aux_sym_8675 (aux_sym_255 aux_sym_8675 (aux_sym_151 (lv.2.2.trans ((aux_sym_10656 g _).trans (aux_sym_10656 g _)))) L1) (AuxNs4961.up aux_sym_10678)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) aux_sym_3759
  have aux_sym_7414 := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((aux_le_lem_6523 w _).trans (aux_le_lem_302 g 2 _))
  have aux_sym_3991 : ∀ B, A 9 (F (F (F (F (F B))))) ≤ aux_sym_8270 F B := fun B => (g.le _).trans (aux_lem_14776 g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, aux_sym_7414, f2 aux_sym_1090 (by omega)⟩
  obtain ⟨q', q0, aux_sym_1492, aux_sym_4565⟩ := aux_sym_6529.AuxNs2140.le_of_matrix_det_lem_37 D H φ _ s s' ⟨aux_sym_6529.aux_sym_7990.aux_lem_9774 b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 h_step_52365))
  replace aux_sym_4565 := fun γ m => (aux_sym_4565 _ γ m).imp fun _ u => And.intro (aux_sym_10111 (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := aux_sym_6529.AuxNs5161.aux_sym_5190 (D := H) (mul_pos M0 q0) (aux_sym_7414.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.aux_sym_5807 3) (show _ ≤ aux_decl_11 (aux_sym_6157 φ) (H.aux_sym_5807 M) (D.aux_sym_5807 (M * L * (d * q))) from fun γ m =>
    aux_sym_1259.2 ⟨aux_sym_10111 (((dvd_mul_right M L).mul_right _).mul_right q') m, aux_sym_4565 γ m⟩)
  have aux_sym_7089 : aux_sym_6058 (F (F (F (F (F B))))) := (f2 (j := 0) aux_sym_8675 (by omega)).trans (aux_sym_10656 g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have aux_sym_4257 : q' ≤ A 2 (F (F B)) := aux_sym_1492.trans (aux_sym_9569 aux_sym_8675 (AuxNs4961.ad aux_sym_8675 (j := 0) le_rfl (aux_sym_2745 aux_sym_8675 (by omega))) (aux_sym_2745 aux_sym_8675 (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    aux_sym_9569 aux_sym_8675 (aux_sym_255 aux_sym_8675 aux_sym_1090 (AuxNs4961.up aux_sym_4257)) (aux_sym_9569 aux_sym_8675 (j := 10) (aux_sym_151 (aux_sym_4181.2.1.1.trans t0)) (aux_sym_2745 aux_sym_8675 (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := AuxNs4961.ad aux_sym_7089 (aux_sym_255 aux_sym_7089 (j := 7) (aux_sym_151 ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (aux_sym_10656 g _))) (aux_sym_151 (le_of_add_le_left E.pos.2.2.2.2))) (aux_sym_151 (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨aux_decl_11 (aux_sym_6157 φ) (H.aux_sym_5807 M) (D.aux_sym_5807 (M * L * (d * q))), fun _ m => (aux_sym_1259.1 m).1, e * w, r, fun y => j y ^ w • z (aux_sym_4062 φ *ᵥ y),
    ⟨⟨fun _ m => aux_sym_10111 lv.2.1 (aux_sym_1259.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((aux_sym_151 ((f2 v1 (by omega)).trans (aux_sym_10656 g _))).trans (aux_sym_3991 B))⟩, v2.trans (aux_sym_3991 B), fun B' u y c => ?_⟩,
    ⟨fun i => aux_sym_2220.2 (And.intro (aux_sym_4350 _ _ w _ aux_sym_7414 aux_sym_4565 (E.aux_sym_4243 i)).1 fun γ m y hy => (aux_sym_1259.1 m).2.elim fun δ k =>
      aux_sym_7167 _ w _ aux_sym_7414 (E.aux_sym_4243 i) δ k.1 _ γ (aux_sym_1259.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        aux_le_lem_1097 (aux_sym_725 _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (aux_mono_lem_10 g 4 u) _ ⟨aux_sym_7610 hh c.1, aux_lem_30636 (aux_lem_2645 (aux_sym_4181.1.trans (t.trans u)) (aux_sym_4181.2.1.1.trans (t.trans u))
      (aux_sym_4876 sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (aux_lem_14776 g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (aux_sym_3336 y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact aux_lem_7231 (a1 i) ((aux_le_lem_2368 9 _).trans (aux_sym_3991 B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (aux_sym_41 hh hx) _ (aux_sym_41 hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (aux_sym_3336 _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (aux_sym_3336 _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (aux_sym_3336 _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (aux_sym_3555 D R h_step_31792).1 _ (aux_sym_41 hh hx')
  have aux_sym_2926 : ∀ η' ∈ D.aux_sym_5807 3, ∀ x ∈ H.X, aux_sym_47 η (aux_sym_4062 φ *ᵥ x') = aux_sym_47 η' (aux_sym_4062 φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((aux_sym_3555 D _ (aux_sym_9924 h_step_31792 (aux_sym_10656 g R))).2.1 _ _ _ _ y (by
      rw [k, ← aux_sym_6529.AuxNs5161.aux_sym_6759]
      exact (aux_sym_6849 D D _ _ _ (aux_sym_6529.AuxNs5161.aux_sym_2279 n) (aux_lem_4423 ⟨aux_sym_41 hh hx, (aux_eq_lem_15017 s' s b).1.2.1, aux_lem_7492 φ ▸ ⟨_, aux_lem_29828, rfl⟩⟩)).1)
      (aux_sym_3763 p aux_sym_3759 aux_sym_6589 (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (eq_of_matrix_lem_814 (((aux_lem_8125 D _).1 γ).1 (aux_sym_10111 (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (aux_sym_2926 η n x' hx' rfl) (aux_sym_2926 _ (mul_mem n (aux_sym_10111 aux_sym_7414 m)) x hx (by rw [aux_sym_10665.P.aux_sym_10662, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from aux_sym_6589, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, aux_sym_8753, -⟩ := aux_decl_821 i hh.1 hd hq (fun g A a e _ x hx => h.aux_decl_16 (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← aux_sym_6373 (show aux_sym_7426 ℝ g * aux_sym_4062 φ = aux_sym_4062 φ * aux_sym_4062 A by rw [← aux_sym_6386, ← aux_eq_lem_15563, ← aux_eq_lem_15563, e])]
    exact aux_sym_9938 a (aux_sym_41 hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 aux_sym_3759.ne') cm)
  exact ⟨δ, aux_sym_1259.2 ⟨aux_sym_10111 (dvd_mul_right M L) u1, γ, m, aux_sym_8753⟩, h.inj (k.trans (aux_eq_lem_11243 aux_sym_8753 x))⟩

end aux_sym_4729.aux_sym_6445.AuxNs1203
