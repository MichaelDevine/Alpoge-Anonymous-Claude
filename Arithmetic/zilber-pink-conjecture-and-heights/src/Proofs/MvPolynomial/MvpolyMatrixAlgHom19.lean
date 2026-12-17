import Proofs.NumberField.NumberFieldMvpolyMatrix119

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval pderiv)
open aux_sym_3620 (aux_sym_6058 aux_sym_8248)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_9930 aux_sym_3795 aux_decl_452 aux_decl_328)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_6415 aux_sym_135)

def aux_sym_6463 {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, aux_sym_10453 Y f ∧ ∀ s, aeval (y s) f = h s
namespace aux_sym_6463
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : aux_sym_6463 y Y h) (l : Y ≤ Y') : aux_sym_6463 y Y' h := let ⟨f, p, e⟩ := a; ⟨f, aux_sym_10453.mono p l, e⟩
theorem congr (a : aux_sym_6463 y Y h) (l : ∀ s, h s = h' s) : aux_sym_6463 y Y h' := funext l ▸ a
theorem aux_sym_9758 (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : aux_sym_10453 Y f) : aux_sym_6463 y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, of_mvpoly_lem_49 p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem aux_sym_353 (hw : ∃ j, ∀ s, y s j = h s) : aux_sym_6463 y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, aux_sym_4958.mono (aux_sym_4958.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : aux_sym_6463 y Y fun _ => n :=
  ⟨_, aux_sym_4958.mono (aux_sym_4958.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem aux_sym_3811 {n : ℤ} (l : n.natAbs ≤ Y) : aux_sym_6463 y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem aux_sym_105 : aux_sym_6463 y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : aux_sym_6463 y Y h) (b : aux_sym_6463 y Y' h') : aux_sym_6463 y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, aux_sym_4958.mono (aux_sym_4958.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem aux_sym_60 (a : aux_sym_6463 y Y h) (b : aux_sym_6463 y Y h') : aux_sym_6463 y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, aux_sym_4958.mono (aux_sym_4958.aux_sym_60 p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem aux_sym_39 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, aux_sym_6463 y Y (F i)) : aux_sym_6463 y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, aux_sym_4958.mono (aux_sym_4958.aux_sym_39 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem aux_sym_273 (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : aux_sym_6415 Y f) :
    aux_sym_6463 y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (aux_sym_9758 hw (f := P) (aux_sym_4958.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem deriv_aeval_of_mvpoly_lem_2 {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (aux_sym_3308 (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, aux_lem_13682]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, aux_lem_16951]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, aux_lem_28156, aux_lem_24532, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem aux_sym_110 {k : AuxStruct297} {z v : ι → k} (a : aux_sym_6463 y Y h) (aux_sym_6589 : v ∈ submoduleFinsetAevalDef Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := aeval_eq_of_mvpoly_ring_hom_lem_30 (z := z) (v := v) (algebraMap k ℂ) f
  have aux_sym_3129 : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [aux_sym_3129, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := deriv_aeval_of_mvpoly_lem_2 (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [aux_sym_6589 f p m.1, map_zero]))
end aux_sym_6463

theorem complex_deriv_eq_lem_50 (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem aux_le_lem_422 {a Y : ℕ} (h : aux_sym_6058 Y) (l : a ≤ 99 * Y) : a ≤ aux_sym_8248 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((aux_sym_3620.aux_le_lem_4 h).trans (aux_sym_3620.aux_le_lem_2757 (a := 1) (by norm_num) Y))

namespace AuxStruct232
variable {g r M N : ℕ} {k : AuxStruct297} {X α ι : Type} [Fintype X] [Fintype α] {D : AuxStruct232 g r M k X α} {δ : D.aux_sym_7350 → k} {Δ : aux_sym_3628 (g + r)}
namespace AuxNs149
theorem aux_le_lem_4993 (ok : D.AuxNs149 N) : Fintype.card D.aux_sym_7350 ≤ N ∧ Fintype.card (aux_sym_6119 g M) ≤ N ∧ Fintype.card (aux_sym_6554 r) ≤ N :=
  have a : Fintype.card D.aux_sym_7350 ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.aux_sym_7350)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.aux_sym_7350)) fun _ _ h => by simpa using h).trans a⟩
theorem aux_lem_10015 (ok : D.AuxNs149 N) (c : aux_sym_2711 M D.T) (o : aux_sym_6554 r) : aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (aux_sym_2649 ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem aux_sym_8284 (ok : D.AuxNs149 N) (c : aux_sym_2711 M D.T) (o : aux_sym_6554 r) (b : aux_sym_6119 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = aux_sym_3795 M (aux_sym_358 D.T) b (aux_sym_2814 D.T o) / aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) := by
  rw [ok.x, aux_sym_10007, Sum.elim_inl, aux_sym_2649 ok.mem.1, aux_sym_2649 ok.mem.1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)]
theorem aux_lem_364 (ok : D.AuxNs149 N) (c : aux_sym_2711 M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem aux_eq_lem_14182 (ok : D.AuxNs149 N) (t : D.aux_sym_6854 δ Δ) (o : aux_sym_6554 r) (b : aux_sym_6119 g M) :
    (D.aux_sym_1797 δ (o, b) : ℂ) = aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 (aux_sym_2814 Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem complex_lem_199 (ok : D.AuxNs149 N) (p q : aux_sym_6119 g M → k) : (fun i => ((aux_sym_5827 D.ζ D.u p q i : k) : ℂ)) =
    aux_sym_5827 (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (D.c₀.1 none) (aux_sym_358 D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact aux_eq_lem_12172 (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem aux_sym_3864 (ok : D.AuxNs149 N) (t : D.aux_sym_6854 δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.auxDef_206 i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.aux_sym_1797 δ p)
    (o : aux_sym_6554 r) (c b : aux_sym_6119 g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = aux_sym_3795 M (aux_sym_358 D.T) e (z s) / aux_sym_3795 M (aux_sym_358 D.T) c (z s)) :
    ∃ h, aux_sym_6463 y (3 * N + 1) h ∧ ∀ s, aux_sym_3795 M (aux_sym_358 D.T) c (z s) ≠ 0 → h s = 2 ^ N * aux_decl_452 M (aux_sym_358 D.T) c (z s) (aux_sym_2814 Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = aux_sym_5827 (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (D.c₀.1 none) (aux_sym_358 D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.complex_lem_199 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = aux_sym_5827 (aux_sym_7288.aux_sym_9820 M) (aux_sym_177 M (D.c₀.1 none) (aux_sym_358 D.T)) 0
      (fun e => aux_sym_3795 M (aux_sym_358 D.T) e (z s) / aux_sym_3795 M (aux_sym_358 D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (aux_sym_6463.aux_sym_39 Finset.univ fun e => (aux_sym_6463.aux_sym_273 a' ((ok.sq c).2 b e)).mul (aux_sym_6463.aux_sym_353 (h2 (o, e)))).mono
    (by have := ok.aux_le_lem_4993.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.aux_sym_7230 c _ (aux_sym_2814 Δ o) hs).1 b, ok.aux_eq_lem_14182 t, Finset.mul_sum, mul_assoc]
end AuxNs149
end AuxStruct232

theorem aux_sym_6989 : cardDef_59 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.aux_sym_7350 → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine aux_iff_lem_1940.2 fun f sf aux_sym_1305 => ?_
  let y : ℂ → γ' ⊕ D.aux_sym_7350 ⊕ D.Φ → ℂ := fun s => Sum.elim (aux_sym_135 κ') (Sum.elim (aux_sym_135 D.x) fun j => D.aux_sym_5926 δ j + s * φ j)
  have aux_sym_2745 : ∀ a ∈ Set.range κ ∪ Set.range (D.aux_sym_1797 δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, aux_sym_6463 y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.aux_sym_3864 t (fun i => aux_sym_2745 _ (.inl (hκ ⟨i, rfl⟩))) (fun p => aux_sym_2745 _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => aux_sym_2814 D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.aux_sym_8284 c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.aux_lem_10015 c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((aux_sym_6463.aux_sym_105 (Y := N)).mul ((aux_sym_6463.aux_sym_353 (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (aux_sym_6463.aux_sym_353 ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.aux_lem_364 c χ), mul_left_comm _ s]
  have P : ∀ j, aux_sym_6463 y (Y + Y) fun _ => aeval (aux_sym_135 (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    aux_sym_6463.aux_sym_9758 (w := fun _ => aux_sym_135 (Sum.elim κ D.x)) (Sum.rec (fun i => aux_sym_2745 _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (aux_sym_4958.mono ((aux_sym_3096.aux_sym_2249.aux_sym_838 _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.aux_sym_7350 → k, ∑ j, (v j : ℂ) * aeval (aux_sym_135 (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (aux_sym_3308 (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(aeval_eq_of_mvpoly_ring_hom_lem_30 _ f).2, aux_sym_3308, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [aux_iff_lem_1940.1 hδ f sf aux_sym_1305, map_zero] at e0
  have K := ((aux_sym_6463.aux_sym_39 Finset.univ fun j => (G j).mul (P j)).mono (aux_le_lem_422 (ok.aux_sym_7269.mono hN)
    ((Nat.add_le_add_right ok.aux_le_lem_4993.1 _).trans (by have : 65536 ≤ N := ok.aux_sym_7269; omega)))).aux_sym_110 (aux_iff_lem_1940.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, complex_deriv_eq_lem_50 _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (aux_sym_3308 (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((complex_deriv_eq_lem_50 _ _).1.trans (mul_zero _)) (complex_deriv_eq_lem_50 _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem aux_lem_14752 : complexSumDef_10 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : aux_sym_358 D.T ∈ aux_sym_5808 g := ok.mem.2
  have aux_sym_8675 : 65536 ≤ N := ok.aux_sym_7269
  have h_step_42461 := ok.aux_le_lem_4993.2.2
  have z0 : ∀ o, aux_sym_2814 D.T o + (0 : ℂ) • aux_sym_2814 Δ o = aux_sym_2814 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : aux_sym_2711 M D.T) o, aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o + (0 : ℂ) • aux_sym_2814 Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.aux_lem_10015 c o
  let y : ℂ → γ ⊕ D.aux_sym_7350 ⊕ D.Φ → ℂ := fun s => Sum.elim (aux_sym_135 κ) (Sum.elim (fun j => j.2.elim (fun p =>
    aux_sym_3795 M (aux_sym_358 D.T) p.2 (aux_sym_2814 D.T p.1 + s • aux_sym_2814 Δ p.1) / aux_sym_3795 M (aux_sym_358 D.T) (j.1.1 p.1) (aux_sym_2814 D.T p.1 + s • aux_sym_2814 Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.aux_sym_5926 δ j + s * φ j)
  have aux_sym_2745 : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, aux_sym_6463 y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (aux_le_lem_422 ok.aux_sym_7269 l)).aux_sym_110 (aux_iff_lem_1940.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.aux_sym_8284 c o b).symm, (complex_deriv_lem_172 τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact complex_deriv_eq_lem_50 _ _
      · exact complex_deriv_eq_lem_50 _ _)
  have V : ∀ j, aux_sym_6463 y 1 fun s => D.aux_sym_5926 δ j + s * φ j := fun j => aux_sym_6463.aux_sym_353 ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_2711 M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * aux_decl_328 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.aux_sym_3864 t (fun i => aux_sym_2745 _ (hκ ⟨i, rfl⟩)) (fun p => aux_sym_2745 _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => aux_sym_2814 D.T o + s • aux_sym_2814 Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have aux_sym_5336 := K ((((aux_sym_6463.aux_sym_105 (Y := N)).mul ((V (c, χ)).aux_sym_60 (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).aux_sym_60
      ((aux_sym_6463.aux_sym_39 Finset.univ fun o => (aux_sym_6463.aux_sym_3811 ((ok.e χ).2 o)).mul
        ((aux_sym_6463.aux_sym_353 (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.aux_sym_5926 δ (c, χ) + s * φ (c, χ) - (D.aux_sym_5926 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (aux_sym_6270 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) s - aux_sym_6270 M (aux_sym_358 D.T) (D.c₀.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) s)))
      ((eventually_all.2 fun o => (aux_lem_19921 τ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 D.c₀ o)).and (aux_lem_19921 τ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← eq_of_complex_lem_15 τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, aux_sym_2217, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((complex_deriv_eq_lem_50 _ _).2.fun_sub (complex_deriv_eq_lem_50 _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((deriv_of_complex_lem_34 τ _ _ (n0 c o)).fun_sub (deriv_of_complex_lem_34 τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have aux_sym_5555 := (mul_eq_zero.1 aux_sym_5336).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at aux_sym_5555
    rw [hψ, hψ]
    linear_combination aux_sym_5555
  obtain ⟨n, m, b, n1, aux_sym_6544, aux_sym_1186⟩ := ok.cons
  have aux_sym_9701 : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans h_step_42461)
  have lin : ∀ χ (u : aux_sym_6554 r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, aux_sym_1186, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have aux_sym_5336 := K ((((aux_sym_6463.aux_sym_3811 aux_sym_6544).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).aux_sym_60
      ((aux_sym_6463.aux_sym_39 m fun μ => (aux_sym_6463.aux_sym_3811 ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((complex_deriv_eq_lem_50 _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (complex_deriv_eq_lem_50 _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 aux_sym_5336]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := eq_of_complex_lem_194 (fun o : aux_sym_6554 r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * aux_sym_154 S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.aux_decl_181 δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (aux_decl_328 M (aux_sym_358 D.T) (c'.1 o) (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) - aux_decl_328 M (aux_sym_358 D.T) (D.c₀.1 none) 0 (aux_sym_2814 Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.aux_sym_7230 _ _ (aux_sym_2814 Δ o) (ok.aux_lem_10015 c' o)).2, ← funext (ok.aux_eq_lem_14182 t o), ← funext (ok.aux_sym_8284 c' o),
      ← ok.complex_lem_199, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end AuxNs893.AuxNs643
