module

public import Proofs.Convex.ConvexMatrixEuclidean
public import Proofs.Convex.ConvexFilterNormLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def aux_sym_4685 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def aux_decl_796 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → AuxNs119) (δ : ℝ) : aux_sym_340 (N' × Unit) :=
  (aux_sym_340.aux_decl_189 N').mul (optionDef_130 M q δ)

def AuxNs295 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → AuxNs119) (δ : ℝ) (e' : aux_sym_340 B) (e : aux_sym_340 A) : Prop :=
  (push (e'.mul (aux_sym_340.aux_decl_189 N)) (aux_sym_4685 φ)).aux_sym_7606 (e.mul (aux_decl_796 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem aux_injective_lem_118 {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (aux_sym_4685 φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem aux_lem_30029 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → AuxNs119) {δ : ℝ}
    {e' : aux_sym_340 B} {e : aux_sym_340 A} {ψ' ψ} (aux_sym_7719 : AuxNs5165 e' ψ') (he : AuxNs5165 e ψ)
    (h_step_2182 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (aux_sym_9320 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.aux_sym_6643 ≤ e.aux_sym_6643 + δ) : AuxNs295 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (aux_decl_796 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_step_8228 : ∀ β β', (∀ l, (e.mul (aux_decl_796 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (h_step_2182 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine aux_lem_5857 (aux_injective_lem_118 hφ) (aux_sym_7719.mul (AuxNs5165.aux_decl_189 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (optionDef_130 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((AuxNs5165.aux_decl_189 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.aux_eq_lem_6393 h₁
    have h₂ := (AuxNs5165.aux_decl_189 N').aux_eq_lem_6393 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := h_step_2182 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (aux_sym_9320 l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases aux_sym_9320 l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [h_step_8228 β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [h_step_8228 β β' h]
  · change e'.aux_sym_6643 + 0 ≤ e.aux_sym_6643 + (0 + δ)
    rwa [add_zero, zero_add]

theorem aux_eq_zero_lem_1255 (A : Type) [Fintype A] : (aux_sym_340.aux_decl_189 A).aux_sym_6549 = 0 := by simp [aux_sym_340.aux_sym_6549, aux_sym_340.aux_decl_189]

private theorem le_of_norm_lem_19 {q : Q → AuxNs119} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (aux_decl_796 N' M q δ).aux_sym_6549 ≤ R := by
  rw [aux_decl_796, aux_sym_340.aux_eq_lem_9183, aux_eq_zero_lem_1255]
  exact max_le hR (Real.iSup_le (norm_le_lem_18 hR hq δ) hR)

theorem exp_log_le_of_matrix_lem_3 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → AuxNs119} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → aux_sym_340 B} {a' : ι → aux_sym_340 B} {b : κ → aux_sym_340 A} {a : ι → aux_sym_340 A} (hb : ∀ k, AuxNs295 φ M q δ (b' k) (b k))
    (ha : ∀ i, AuxNs295 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).aux_sym_6549 ≤ R) (ra' : ∀ i, (a' i).aux_sym_6549 ≤ R)
    (aux_sym_8370 : ∀ k, (b k).aux_sym_6549 ≤ R) (aux_sym_5026 : ∀ i, (a i).aux_sym_6549 ≤ R) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 1 b' a' m).ex F 1 ≤ (aux_sym_5631 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (of_matrix_lem_338 F (s := 1) one_pos b' a' m (fun _ : Unit => aux_sym_340.aux_decl_189 N) (fun _ : Unit => aux_sym_340.aux_decl_189 N) 1
    hR rb' ra' (fun _ => (aux_eq_zero_lem_1255 N).trans_le hR) fun _ => (aux_eq_zero_lem_1255 N).trans_le hR).1
  have down := (of_matrix_lem_338 F (s := 1) one_pos b a m (fun _ : Unit => aux_decl_796 N' M q δ)
    (fun _ : Unit => aux_decl_796 N' M q δ) 1 hR aux_sym_8370 aux_sym_5026 (fun _ => le_of_norm_lem_19 hR hq δ) fun _ => le_of_norm_lem_19 hR hq δ).2
  have mid := aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (aux_sym_352 1 (aux_decl_796 N' M q δ) (aux_decl_796 N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [aux_decl_796, aux_eq_lem_7883, aux_eq_lem_7942 F zero_le_one, one_mul]
    exact exp_log_le_of_norm_lem_7 F hR hq δ one_pos
  rw [aux_eq_lem_8255, aux_eq_lem_7942 F zero_le_one, mul_one, exp_log_of_matrix_lem F (aux_injective_lem_118 hφ)] at up
  rw [aux_eq_lem_8255] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (aux_sym_10314.aux_le_lem_863 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def aux_sym_7087 (R : ℝ) (e' e : aux_sym_340 A) : Prop := ∃ f, e'.AuxNs6408 R f ∧ f.AuxNs1515 e

theorem aux_sym_7087.up {R : ℝ} {e' e : aux_sym_340 A} (h : aux_sym_7087 R e' e) (c : ℝ) : aux_sym_7087 R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem aux_sym_7087.mul {R : ℝ} {e' e : aux_sym_340 A} {f' f : aux_sym_340 B} (h : aux_sym_7087 R e' e) (h' : aux_sym_7087 R f' f) :
    aux_sym_7087 R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def auxDef_4704 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → AuxNs119) (δ R : ℝ) (e' : aux_sym_340 B) (e : aux_sym_340 A) : Prop :=
  ∃ f' f, e'.aux_sym_7606 f' ∧ AuxNs295 φ M q δ f' f ∧ aux_sym_7087 R f e ∧ f'.aux_sym_6549 ≤ R ∧ f.aux_sym_6549 ≤ R

theorem exp_log_le_of_matrix_lem_9 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → AuxNs119} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → aux_sym_340 B} {a' : ι → aux_sym_340 B} {b : κ → aux_sym_340 A} {a : ι → aux_sym_340 A} (hb : ∀ k, auxDef_4704 φ M q δ R (b' k) (b k))
    (ha : ∀ i, auxDef_4704 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (aux_sym_5631 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (aux_sym_5631 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ h_step_49465 h_step_21621 h_step_10643 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ h_step_6678 h_step_38713 using ha
  choose b₃ h_step_49465 h_step_11590 using h_step_49465
  choose a₃ ha₃ h_step_19746 using ha₃
  have h₁ := aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := exp_log_le_of_matrix_lem_3 F hφ hR hq hb₂ ha₂ h_step_21621 h_step_6678 h_step_10643 h_step_38713 m
  have h₃ := exp_log_le_of_matrix_lem_7 F (s := 1) one_pos hR h_step_49465 ha₃ m
  have h₄ := le_of_matrix_lem_90 F (s := 1) one_pos h_step_11590 h_step_19746 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (aux_sym_10314.aux_le_lem_863 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem eq_of_finset_lem_430 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem eq_of_finset_lem_59 {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end aux_sym_4249.AuxNs65.AuxNs5422
