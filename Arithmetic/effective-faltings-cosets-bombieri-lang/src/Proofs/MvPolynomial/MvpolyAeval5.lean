module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs552
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435

theorem aux_lem_7501 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, aux_sym_6714 h hb, hz⟩

theorem aux_sym_3880 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, heq⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_8036, heq⟩

theorem aux_sym_9639 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_7501 h (hP.2.2.1 b),
    fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

theorem aux_sym_8916 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : auxDef_12992 g P T m k f) : auxDef_12992 g' P T m k f :=
  ⟨aux_sym_9639 h hf.1, hf.2.1.trans h, fun i => aux_sym_3880 h (hf.2.2 i)⟩

theorem aux_sym_5828 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : AuxNs3507 g P m k f) : AuxNs3507 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => aux_sym_3880 h (hu l), hfr⟩

theorem aux_lem_26012 {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (aux_sym_5952 : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, AuxNs6360 g w (f i / J ^ m)) (i j : Fin N) :
    AuxNs6360 (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, mvpoly_lem_83 _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using mvpoly_lem_66 (σ := τ) h1
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', h_step_1158, hab'⟩ := hf j
  have h_step_45809 : J ^ m ≠ 0 := pow_ne_zero _ aux_sym_5952
  have h_step_27332 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_step_1158 (div_ne_zero h0 h_step_45809)
  refine ⟨a * b', b * a', ?_, ?_, by simp [aux_sym_989, h_step_27332], ?_⟩
  · rw [two_mul]; exact aux_lem_8754 ha hb'
  · rw [two_mul]; exact aux_lem_8754 hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem aux_sym_10095 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem aux_le_lem_5468 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 3 * x ≤ G x := by
  have := aux_sym_10095 hG x
  nlinarith

theorem aux_decl_373 {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have aux_sym_9222 := aux_le_lem_5468 hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((aux_sym_9222 _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (aux_sym_9222 _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (aux_sym_9222 g).trans' (by omega)
  have aux_sym_4071 : 2 * c ≤ G c := (aux_sym_9222 c).trans' (by omega)
  have h_step_49279 : A ≤ G (G g) := mono hgA
  have h_step_33723 : A ≤ G (G c) := mono (by omega)
  have h_step_51362 : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := h_step_49279.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := aux_sym_9222 A; have := mono h_step_49279; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have aux_sym_7858 : A ≤ G' c := h_step_33723.trans (lift 2 (by norm_num) c)
  have h_step_29328 : c ≤ G (G c) := by have := aux_sym_9222 (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := aux_sym_9222 (G (G c)); omega
  have aux_sym_755 : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have aux_sym_6595 : 2 * A * m ≤ G' g := by
    have h_step_52638 : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := aux_sym_10095 hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono h_step_49279
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have aux_sym_8197 : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have h_step_24503 : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := aux_sym_9222 (G (G (G c))); have := aux_sym_9222 (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := aux_sym_10095 hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩

end aux_sym_5167.AuxNs890.AuxNs552
