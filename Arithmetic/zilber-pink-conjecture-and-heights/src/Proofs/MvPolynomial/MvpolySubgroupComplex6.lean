import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixComplex102
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.Convex.ConvexMvpolyMatrix10

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6211.AuxNs674
open aux_sym_6671 aux_sym_4729.K MvPolynomial aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_7188.K Function
open AuxNs6332 (aux_sym_10149)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem of_complex_lem_212 (h : aux_sym_3475 Φ j x u) {s : ℂ} (s0 : s ≠ 0) : aux_sym_3475 Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem aux_lem_33431 (h : aux_sym_3475 Φ j x u) : aux_sym_7730 Φ x u := by simpa using h 1 one_ne_zero
theorem injective_of_complex_lem_10 (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def aux_sym_8100 (p : (aux_sym_5412 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := aux_sym_7730 (aux_sym_9551 p.1) p.2.1 p.2.2
def AuxNs378 (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : aux_sym_5412 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → aux_sym_8100 (c, s • x, s ^ j • u)
def aux_sym_3322 (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (aux_sym_5412 (κ ⊕ Option μ) d → ℂ) × (aux_sym_5412 (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : aux_sym_5412 (κ ⊕ Option (μ ⊕ μ)) d → ℂ, AuxNs378 Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, aux_sym_8100 (c, x, w) →
    aux_sym_8100 (p.1, x, fun q a => w q (.inl a)) ∧ aux_sym_8100 (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [aux_sym_5171 auxDef_12410 s] [aux_sym_2733 s (Fintype.card κ) 2] [aux_sym_2733 s d 2] [aux_sym_2733 s N 2]
theorem of_card_lem_3 [aux_sym_2733 s (Fintype.card μ) 3] : aux_sym_7604 (s.aux_sym_326 40) (aux_sym_8100 (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : aux_sym_7604 (s.aux_sym_326 40) fun p : (aux_sym_5412 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (aux_sym_9551 p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := aux_sym_10488 s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (aux_sym_9551 p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : aux_sym_7604 (s.aux_sym_326 0) Y) [aux_sym_2733 s j 2]
include h
theorem of_card_lem_36 [aux_sym_2733 s (Fintype.card μ) 3] : aux_sym_7604 (s.aux_sym_326 50) (AuxNs378 (μ := μ) (d := d) Y j N) := by
  have := (aux_sym_7622.aux_decl_157 (s := s) h).comp
  have := (aux_sym_7622.aux_decl_157 (s := s) (of_card_lem_3 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold AuxNs378
  exact aux_sym_10488 s 50
theorem of_card_lem_81 [n : aux_sym_2733 s (Fintype.card μ) 2] : aux_sym_7604 (s.aux_sym_326 60) (aux_sym_3322 (μ := μ) (d := d) Y j N) := by
  have := (aux_sym_7622.aux_decl_157 (s := s) h).comp
  have := (aux_sym_7622.aux_decl_157 (s := s) (of_card_lem_36 (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (aux_sym_7622.aux_decl_157 (s := s) (of_card_lem_3 (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : aux_sym_2733 s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (aux_sym_7622.aux_decl_157 (s := s) (of_card_lem_3 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold aux_sym_3322
  exact aux_sym_10488 s 60
end
variable {D : AuxStruct54} {M k N b : ℕ} {μ : Type} {u : aux_sym_3583 D.n ℝ → Fin N → μ → ℂ} {γ : aux_sym_5527 D.n} (cn : aux_sym_10665.auxDef_10560)
include cn
theorem aux_iff_lem_176 (g : γ ∈ D.aux_sym_5807 M) (i : Injective (u D.y₀)) {q a : Fin N} (h : aux_sym_8306 D k u γ q a) (q' : Fin N) : aux_sym_8306 D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 g) aux_sym_4150).1) ((h _ aux_sym_4150).symm.trans (e _ aux_sym_4150))), fun e => e ▸ h⟩
theorem aux_exists_lem_155 (ge : subgroupDef_26 D M b) (h : ∀ γ ∈ D.aux_sym_5807 M, aux_sym_4990 b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, aux_sym_8306 D k u γ q (e q)) (g : γ ∈ D.aux_sym_5807 M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, aux_sym_8306 D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.aux_sym_5807 M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, aux_sym_8306 D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [aux_sym_324, show aux_sym_10665.aux_sym_364 D 1 = 1 from L.aux_eq_lem_9070, aux_eq_lem_13875 cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [aux_sym_10662, p q _ (aux_sym_9938 (aux_lem_7335 a') m), p' _ y m, smul_smul, ← mul_pow, aux_sym_1428, (aux_sym_8275 cn (aux_lem_7335 a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem aux_sym_8430 (aux_sym_6351 : auxDef_6918) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (aux_sym_8675 : aux_sym_6058 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (aux_sym_7769 : aux_sym_7604 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, AuxNs378 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ aux_sym_3322 Y j N (a i, a l)) {a : aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : AuxNs378 Y j N a) :
    ∃ a', AuxNs378 Y j N a' ∧ AuxNs30 (A 20 b) (aux_sym_9551 a') ∧ (aux_sym_3322 Y j N (a, a') ∨ aux_sym_3322 Y j N (a', a)) := by
  have e0 : (aux_sym_4813 aux_sym_8675).aux_sym_326 0 = b := rfl
  have nn : ∀ a i, a ≤ b → aux_sym_2733 (aux_sym_4813 aux_sym_8675) a i := fun a i h => ⟨(h.trans e0.ge).trans (aux_sym_4813 aux_sym_8675).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨aux_sym_5 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) c 9 := ⟨t1.trans (aux_sym_5 _ _ _)⟩
  have l1 : Fintype.card (aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have aux_sym_1247 : N.factorial ^ c ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have aux_sym_2187 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have d0 : aux_sym_7604 ((aux_sym_4813 aux_sym_8675).aux_sym_326 0) Y := P.aux_lem_13039 aux_sym_7769 e0.ge
  have d2 := P.aux_lem_13039 (of_card_lem_81 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (aux_sym_4813 aux_sym_8675) d0) (aux_le_lem_1210 aux_sym_8675 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.aux_lem_13039 (of_card_lem_36 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (aux_sym_4813 aux_sym_8675) d0) (aux_le_lem_1210 aux_sym_8675 50)
  obtain ⟨a', p, q, e⟩ := aux_sym_6351 _ (A 1 b) _ (AuxNs378 Y j N) (aux_sym_3322 Y j N) (aux_sym_8675.trans (P.aux_le_lem_2368 1 b)) l1 aux_sym_1247 d1 d2 h a g
  exact ⟨a', p, of_card_lem_56 (fun i => AuxNs924.aux_sym_8505 (q (i, ())) ((aux_sym_6445.aux_eq_lem_9196 9 1 b).trans_le (aux_sym_6445.aux_le_lem_6523 (by omega) b))) (aux_sym_2187.trans (aux_sym_6445.aux_le_lem_6523 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : AuxStruct23.aux_sym_7418 D M θ k)
theorem aux_sym_2778 {y} (hy : y ∈ D.X) : θ y ∈ aux_sym_10149 D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem aux_decl_275 (sym : auxDef_3028) {v : _ → Fin N → ν → ℂ} (s : AuxStruct242 D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : aux_sym_5412 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, AuxNs378 (· ∈ aux_sym_10149 D.X θ) j N c ∧ ∀ y ∈ D.X, aux_sym_3475 (aux_sym_9551 c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : aux_sym_5412 _ (N * (j + 1)) → ℂ, aux_sym_9551 c = Φ := ⟨_, coeff_eq_of_mvpoly_lem_9 d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => injective_of_complex_lem_10 (i y hy) (pow_ne_zero j t0) e, fun s s0 => of_complex_lem_212 (h y hy) t0 s s0⟩
variable (aux_sym_2358 : auxDef_13910) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include aux_sym_2358 n0
theorem aux_sym_3389 {c : aux_sym_5412 (Fin r ⊕ Option ν) d → ℂ} (h : AuxNs378 (· ∈ aux_sym_10149 D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, AuxStruct242 D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ aux_sym_9773 (aux_sym_9551 c) D v θ j :=
  aux_sym_2358 D M k _ _ θ j N (aux_sym_9551 c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (aux_sym_2778 hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, aux_sym_7730 Φ x u → Injective u →
  ∀ u', aux_sym_7730 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem aux_sym_6291 (sym : auxDef_3028) (ge : subgroupDef_26 D M b) {T : Finset (aux_sym_5527 D.n)} (t2 : ∀ g, g ∈ T ↔ aux_sym_4990 b g)
    (a : Fin (N.factorial ^ T.card + 1) → aux_sym_5412 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, AuxNs378 (· ∈ aux_sym_10149 D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ aux_sym_3322 (· ∈ aux_sym_10149 D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => aux_sym_3389 W aux_sym_2358 n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have aux_sym_6371 : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := aux_decl_275 W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    aux_exists_lem_155 cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ aux_sym_6371
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (injective_of_complex_lem_10 (aux_sym_6371 y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (injective_of_complex_lem_10 (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (injective_of_complex_lem_10 (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (aux_sym_1028 : aux_sym_7188.complexDef_243) {u : _ → Fin N → Fin m → ℂ} {Γ o} (aux_sym_3836 : aux_sym_8690 D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, aux_sym_3475 Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ aux_sym_7730 Φ (θ y) v) (g g' : Fin m → ν) {c : aux_sym_5412 (Fin r ⊕ Option ν) d → ℂ}
    (gc' : AuxNs378 (· ∈ aux_sym_10149 D.X θ) j N c) (h : ∀ x ∈ aux_sym_10149 D.X θ, ∀ w : Fin N → ν → ℂ, aux_sym_7730 (aux_sym_9551 c) x w →
      aux_sym_7730 Φ₀ x (fun q => w q ∘ g) ∧ aux_sym_7730 Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', aux_sym_8690 D M (k * j) u' Γ o' ∧ aux_sym_9773 Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := aux_sym_3836
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, ch⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, -, aux_sym_9490, C, aux_sym_4648⟩ := aux_sym_3389 W aux_sym_2358 n0 gc'
  obtain ⟨y₀, m₀, aux_sym_9042⟩ := ch.aux_sym_9042 (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (aux_decl_241 D).sub_mem (aux_sym_3055 _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (aux_lem_33431 (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (aux_sym_2778 m₀) _ (aux_lem_33431 (aux_sym_9490 y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (aux_sym_9042 (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (aux_sym_2778 hy) _ (aux_lem_33431 (aux_sym_9490 y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, aux_sym_8306 D (k * j) w γ q q' → aux_sym_8306 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.aux_sym_5807 M, ∀ q q', aux_sym_8306 D (k * j) u γ (f q) (f q') ↔ aux_sym_8306 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := aux_sym_2416 γ a
    have t : aux_sym_8306 D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (aux_sym_9938 (aux_lem_7335 a) hy), p q y hy]; rfl
    exact (aux_iff_lem_176 cn a (inj _ aux_sym_4150) t _).trans (f.injective.eq_iff.trans (aux_iff_lem_176 cn a (i' _ aux_sym_4150) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => aux_sym_3055 q _, fun γ a => (aux_sym_2416 γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (aux_sym_9490 y hy t t0)).2, C, fun y hy => le_trans ?_ (aux_sym_4648 y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] aux_sym_9551 A
theorem aux_sym_3926 (aux_sym_1028 : aux_sym_7188.complexDef_243) {u : _ → Fin N → Fin m → ℂ} {Γ o} (aux_sym_3836 : aux_sym_8690 D M (k * j) u Γ o) {c₀ c : aux_sym_5412 (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, aux_sym_3475 (aux_sym_9551 c₀) j (θ y) (u y)) (gc : AuxNs378 (· ∈ aux_sym_10149 D.X θ) j N c)
    (e : aux_sym_3322 (· ∈ aux_sym_10149 D.X θ) j N (c₀, c) ∨ aux_sym_3322 (· ∈ aux_sym_10149 D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', aux_sym_8690 D M (k * j) u' Γ o' ∧ aux_sym_9773 (aux_sym_9551 c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ aux_sym_7730 (aux_sym_9551 c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (aux_sym_2778 hy)
    exact ⟨v, fun _ _ => a _ _, aux_lem_33431 (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W aux_sym_2358 n0 @pm aux_sym_1028 aux_sym_3836 p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W aux_sym_2358 n0 @pm aux_sym_1028 aux_sym_3836 p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem mvpoly_complex_exists_lem (aux_sym_1028 : aux_sym_7188.complexDef_243) (sym : auxDef_3028) (aux_sym_6351 : auxDef_6918) {u : _ → Fin N → Fin m → ℂ} {Γ o} (aux_sym_8675 : aux_sym_6058 b) (l : D.n + r + j + N + m ≤ b)
    (ge : subgroupDef_26 D M b) (aux_sym_7769 : aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ)) (aux_sym_3836 : aux_sym_8690 D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', AuxNs30 (A 20 b) Φ ∧ aux_sym_8690 D M (k * j) u' Γ o' ∧ aux_sym_9773 Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := aux_decl_275 W sym aux_sym_3836.1 aux_sym_3836.2.1
  obtain ⟨T, t1, t2⟩ := AuxNs3530.finset_card_iff_lem_4 D.n b
  have aux_sym_6909 := aux_sym_6291 (j := j) (ν := Fin m) cn W aux_sym_2358 n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := aux_sym_8430 (Y := (· ∈ aux_sym_10149 D.X θ)) aux_sym_6351 aux_sym_8675 l t1 aux_sym_7769 aux_sym_6909 g₀
  obtain ⟨u', o', h⟩ := aux_sym_3926 cn W aux_sym_2358 n0 @pm aux_sym_1028 aux_sym_3836 p₀ gc e
  exact ⟨aux_sym_9551 c, u', o', al, h⟩
omit W n0 pm
theorem aux_lem_4087 (aux_sym_1028 : aux_sym_7188.complexDef_243) (sym : auxDef_3028) (aux_sym_1508 : auxDef_13631) (aux_sym_6351 : auxDef_6918) : auxDef_13116 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact mvpoly_complex_exists_lem cn W aux_sym_2358 B.model.ne (fun h i => ((aux_sym_1508 _ _ _ _ _ _ h).2.1 i).2) aux_sym_1028 sym aux_sym_6351

end aux_sym_4729.AuxNs6211.AuxNs674
