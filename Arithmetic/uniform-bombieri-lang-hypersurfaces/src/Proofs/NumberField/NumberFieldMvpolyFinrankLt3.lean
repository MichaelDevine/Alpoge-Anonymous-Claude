import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

private theorem aux_lt_lem_966 {G : ℕ → ℕ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem aux_le_lem_5097 {G : ℕ → ℕ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem aux_le_lem_4163 {G : ℕ → ℕ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (aux_lt_lem_966 h c).le) k b)

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_lem_7501 {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, ht⟩

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x :=
  aux_lem_7501 h hg

private theorem aux_sym_7553 {Q : System} {g g' : ℕ} (h : Q.AuxNs32 g) (hg : g ≤ g') : Q.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => ⟨aux_sym_6714 (h.2 i).1 hg, fun S => ⟨aux_sym_6714 ((h.2 i).2 S).1 hg,
    aux_sym_6714 ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem aux_sym_5411 {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : AuxNs4866 g z) (hg : g ≤ g') :
    AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => aux_sym_10705 (hw l) hg, hgen⟩

private theorem aux_sym_6756 {n r s s' : ℕ} {X : aux_sym_6047 n} {e : Fin r → X.K} (h : X.AuxStruct302 s e) (hs : s ≤ s') :
    X.AuxStruct302 s' e :=
  ⟨h.1.trans hs, fun i => aux_sym_10705 (h.2 i) hs⟩

private theorem aux_lem_20275 {Q : System} {n s s' : ℕ} {X : aux_sym_6047 n} {x : Fin Q.N → X.K} (h : Q.AuxNs1374 X s x)
    (hs : s ≤ s') : Q.AuxNs1374 X s' x := by
  obtain ⟨hQ, aux_sym_2720, ⟨aux_sym_2202, h_step_42239, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨aux_sym_7553 hQ hs, aux_sym_5411 aux_sym_2720 hs, ⟨aux_sym_2202, h_step_42239, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨aux_sym_6756 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, aux_sym_5406⟩ := (hz z hz').2 p hp
  exact ⟨a, aux_sym_10705 ha hs, aux_sym_5406⟩

private theorem aux_lem_1487 {n s s' : ℕ} {X : aux_sym_6047 n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : aux_sym_3292 X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, aux_sym_6756 hw hs, hgen, hadj⟩

theorem aux_lem_24650 : auxDef_10010 := by
  intro hP h_step_6722 hSM G G' hG h_step_45528 h_step_33883 h_step_36310 g Q hQ hL hF F _ _ aux_sym_8921 x S aux_sym_2202 hS h_step_52168
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x aux_sym_2202
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, h_step_13781, h_step_36500, halg⟩ :=
    h_step_45528 g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (aux_lt_lem_966 hG s).le
  have h_step_39585 : ¬ aux_sym_6190 (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    h_step_36500 (aux_lem_7501 h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact aux_le_lem_4163 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', h_step_50758, h_step_30953, h_step_54029, h_step_17875, h_step_41950, h_step_54912, h_step_39156⟩ :=
    h_step_33883 s (G^[3] s) n Q F x p₀ T (aux_sym_7553 hQ hgs) hL aux_sym_2202 hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((aux_lt_lem_966 hG _).le.trans (aux_lt_lem_966 hG _).le)) h_step_39585 halg
  have := h_step_50758
  have aux_sym_4074 : G s ≤ G (G s) := (aux_lt_lem_966 hG (G s)).le
  have h_step_50500 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact aux_le_lem_5097 hG (aux_sym_8921.trans (hgs.trans hs1)) h_step_30953
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := h_step_36310 (G (G s)) n Q X F E z x' S hL hF (aux_lem_20275 h_step_41950 aux_sym_4074)
    (aux_lem_1487 h_step_54029 aux_sym_4074) h_step_50500 h_step_17875 hS h_step_39156 fun v aux_sym_6589 hW => h_step_6722 Q F E x (z.val ∘ x') S hL h_step_54912 h_step_52168 v aux_sym_6589 hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, h_step_31306, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL h_step_54912 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, h_step_31306, hle₁.trans ?_⟩
  have hprime : 0 ≤ primeSum_2 S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_step_47354 : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans aux_sym_4074)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact aux_le_lem_4163 hG (by norm_num) s
    exact_mod_cast this.trans h_step_13781
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end aux_sym_5167.aux_sym_7962.Cone
