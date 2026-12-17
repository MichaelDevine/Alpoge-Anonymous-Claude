import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Matrix.MatrixDetRingHom34

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs3922
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix
open aux_sym_6671.aux_sym_10665 (aux_decl_156)
variable {D : AuxStruct54} {R R' M M' k : ℕ} {C : D.AuxNs171} {α : aux_sym_5046 D.n ℚ}

theorem aux_sym_9924 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨aux_lem_12693 h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => aux_lem_7231 (h.2.2 i) l⟩
theorem aux_decl_78 (h : D.AuxNs199 D α) : aux_sym_3340 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (aux_sym_4062 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]
theorem aux_eq_lem_15413 : aux_decl_598 C M M' α = complexDef_366 D.X (C.θ M) fun y => C.θ M' (aux_sym_4062 α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem aux_decl_43 (a b : aux_sym_5527 D.n) (x : aux_sym_3583 D.n ℝ) : aux_sym_47 (a * b) x = aux_sym_47 a (aux_sym_47 b x) := by
  unfold aux_sym_47
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem aux_decl_362 (x : aux_sym_3583 D.n ℝ) : aux_sym_47 1 x = x := by
  unfold aux_sym_47
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem aux_sym_76 (f : ∀ i, D.AuxStruct153 M k (C.θ M · i)) {t δ : aux_sym_5527 D.n} (h : δ ∈ D.aux_sym_5807 M) {u} (g : aux_decl_598 C M M (aux_sym_5088 t) u) : aux_decl_598 C M M (aux_sym_5088 (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := AuxNs34.aux_sym_3705 (inv_mem h) m
  have c : aux_sym_47 δ (aux_sym_47 δ⁻¹ x) = x := by rw [← aux_decl_43, mul_inv_cancel, aux_decl_362]
  have k : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (aux_sym_47 γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [AuxNs34.aux_eq_lem_7574, aux_decl_43, c, ← AuxNs34.aux_eq_lem_7574]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem aux_sym_3129 (h : aux_sym_2788 D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.AuxNs6209.aux_sym_1298 R _ (K.AuxNs6209.aux_sym_2284 Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem aux_sym_4897 : auxDef_707 := fun F S g nm red cone aux_sym_6753 mult aux_sym_525 dep aux_sym_2255 fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ aux_sym_8270 F R := fun R h => aux_lem_14776 g h R
  have le : ∀ R, R ≤ F R := aux_le_lem_302 g (Nat.zero_le 9)
  have aux_sym_1945 : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (aux_sym_1134 h).trans (aux_le_lem_302 g (by omega) _)
  have aux_sym_10046 : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have aux_sym_2187 : ∀ {R}, aux_sym_2788 D R → AuxNs34 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, aux_sym_2788 D R → auxDef_6426 ℝ R (0 : aux_sym_3583 D.n ℝ) := fun h j => AuxNs924.aux_sym_738 (le_trans (by norm_num) h.1)
  have u1 : F R ≤ aux_sym_8270 F R := up (j := 1) R (by omega)
  have aux_sym_8753 : F (F R) ≤ aux_sym_8270 F R := up (j := 2) R (by omega)
  have h_step_33566 : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (aux_sym_6753 D R _ sd le_rfl).1
  have aux_sym_1186 := nm.nm D 3 R sd (aux_sym_2187 sd)
  obtain ⟨k, hk, -, -, aux_sym_4243, -⟩ := aux_sym_1186.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨aux_lem_12693 sd.1 (lR.trans u1), (aux_sym_1945 ?_).trans aux_sym_8753, k, hk.trans u1, aux_sym_4243⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := aux_sym_10046 (F R); have := aux_sym_1186.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ aux_sym_8270 F R := ((aux_sym_9569 (b := F R) (by omega) (by omega)).trans (aux_le_lem_302 g (by omega) _)).trans aux_sym_8753
    rw [aux_sym_3388.aux_sym_68, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := aux_sym_525 D R _ sd u1 k aux_sym_4243 y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (aux_sym_47 γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < aux_sym_8270 F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := aux_sym_1945 (by have := aux_sym_10046 R; omega)
    refine ⟨_, b.1, (1 / aux_sym_8270 F R) ^ aux_sym_8270 F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := aux_sym_2255 D (F R) _ (aux_sym_9924 sd lR) aux_sym_8753 c hc _ ⟨my, (aux_sym_3129 sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (aux_sym_8270 F R + m) _ (aux_sym_9924 sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < aux_sym_8270 F (aux_sym_8270 F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : aux_sym_2788 D (aux_sym_8270 F R + q) := aux_sym_9924 sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize aux_sym_8270 F R + q = T at s0 l sq ⊢
    have s1 := aux_sym_9924 s0 (le T)
    have s2 := aux_sym_9924 s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have aux_sym_2908 : AuxNs34 M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have h_step_49172 : AuxNs34 M (F (F T)) := ⟨aux_sym_2908.1, aux_sym_2908.2.1, aux_sym_2908.2.2.trans (le _)⟩
    have aux_sym_9297 := nm.nm D M _ s1 aux_sym_2908
    have h_step_26542 := nm.nm D 3 _ s1 (aux_sym_2187 s1)
    obtain ⟨k', -, -, -, h_step_34112, -⟩ := aux_sym_9297.bs
    refine ⟨M, a, 𝒜, AuxNs591.mono ⟨⟨lv, o⟩, ⟨aux_sym_1945 ?_, aux_lem_7231 aux_sym_9297.ζ (le _), aux_lem_7231 h_step_26542.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := aux_sym_10046 (F (F T)); have := aux_sym_9297.r; have := h_step_26542.r; have := s2.2.1.1; have := le (F T); omega
    · rw [aux_eq_lem_15413]
      exact aux_lem_16257 (nm.aux_sym_8744 D D _ 0 M 3 _ s1 s1 aux_sym_2908 (aux_sym_2187 s1) (sq i) (z0 s1) (aux_decl_78 (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M aux_sym_2908.1 aux_sym_2908.2.2).2 γ (AuxNs34.aux_lem_26490 hγ fun _ _ => one_dvd _)
      have e : aux_decl_598 (S.C D) M M (aux_sym_5088 γ) = aux_decl_598 (S.C D) M M (aux_sym_5088 t) := funext fun u => propext
        ⟨fun p => by simpa using aux_sym_76 h_step_34112 (inv_mem hδ) p, fun p => by simpa using aux_sym_76 h_step_34112 hδ p⟩
      rw [e, aux_eq_lem_15413]
      exact nm.aux_sym_8744 D D _ 0 M M _ s2 s2 h_step_49172 h_step_49172 (fun i j => AuxNs924.aux_lem_17504 (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (aux_decl_78 (AuxNs34.aux_lem_10051 t1))

theorem aux_sym_2717 : auxDef_13635 := fun sz F S g aux_sym_4897 D R sd y k _ r i aux_sym_5026 => by
  obtain ⟨c, h⟩ := aux_sym_4897 D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.aux_lem_10807 g
  have g2 := N.aux_lem_20590 g1
  have h_step_33566 : 65536 ≤ R := sd.1
  have aux_sym_7933 : R ≤ aux_sym_8270 F R := aux_le_lem_302 g1 (Nat.zero_le 9) R
  have l1 : F R ≤ aux_sym_17 (aux_sym_8270 F) R := (aux_lem_14776 g (j := 1) (k := 99) (by omega) R).trans (aux_lem_14776 g1 (j := 1) (k := aux_sym_8270 F R) (by omega) R)
  have aux_sym_1247 : e ≤ aux_sym_8270 (aux_sym_17 (aux_sym_8270 F)) R := l.trans ((g2.mono l1).trans (aux_lem_14776 g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i aux_sym_5026
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o aux_sym_1247) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end aux_sym_4729.Z.AuxNs3922
