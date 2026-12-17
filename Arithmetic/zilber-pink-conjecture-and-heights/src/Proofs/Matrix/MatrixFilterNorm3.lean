module

public import Proofs.Convex.ConvexMatrixEuclidean2
public import Proofs.Convex.ConvexFilterNormLe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def aux_sym_4685 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def aux_decl_796 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → AuxNs119) (δ : ℝ) : aux_sym_340 (N' × Unit) :=
  (aux_sym_340.aux_decl_189 N').mul (optionDef_130 M q δ)

def AuxNs295 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → AuxNs119) (δ : ℝ) (e' : aux_sym_340 B)
    (e : aux_sym_340 A) : Prop :=
  (push (e'.mul (aux_sym_340.aux_decl_189 N)) (aux_sym_4685 φ)).aux_sym_7606 (e.mul (aux_decl_796 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem aux_injective_lem_118 {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (aux_sym_4685 φ) := by
  intro β β' h
  simp only [aux_sym_4685, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem aux_lem_30029 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → AuxNs119)
    {δ : ℝ}
    {e' : aux_sym_340 B} {e : aux_sym_340 A} {ψ' ψ} (aux_sym_7719 : AuxNs5165 e' ψ') (he : AuxNs5165 e ψ)
    (h_step_2182 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (aux_sym_9320 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.aux_sym_6643 ≤ e.aux_sym_6643 + δ) : AuxNs295 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (aux_decl_796 N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_step_8228 : ∀ β β', (∀ l, (e.mul (aux_decl_796 N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (h_step_2182 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine aux_lem_5857 (aux_injective_lem_118 hφ) (aux_sym_7719.mul (AuxNs5165.aux_decl_189 N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, aux_sym_4685, aux_decl_796, aux_sym_340.mul, he.one, aux_sym_340.aux_decl_189, optionDef_130]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.aux_eq_lem_6393 h₁
    have hn := congrFun ((AuxNs5165.aux_decl_189 N').aux_eq_lem_6393 h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [optionDef_130] using h₄
    have hα : α = (φ β₀).1 :=
      h_step_2182 _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases aux_sym_9320 l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases aux_sym_9320 l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := h_step_8228 β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := h_step_8228 β β' h
      rfl
  · simpa [aux_decl_796, aux_sym_340.mul, aux_sym_340.aux_decl_189, optionDef_130] using hw

theorem aux_eq_zero_lem_1255 (A : Type) [Fintype A] : (aux_sym_340.aux_decl_189 A).aux_sym_6549 = 0 := by
  simp [aux_sym_340.aux_sym_6549, aux_sym_340.aux_decl_189]

private theorem le_of_norm_lem_19 {q : Q → AuxNs119} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (aux_decl_796 N' M q δ).aux_sym_6549 ≤ R := by
  rw [aux_decl_796, aux_sym_340.aux_eq_lem_9183, aux_eq_zero_lem_1255]
  exact max_le hR (Real.iSup_le (norm_le_lem_18 hR hq δ) hR)

theorem exp_log_le_of_matrix_lem_3 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → AuxNs119} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → aux_sym_340 B} {a' : ι → aux_sym_340 B} {b : κ → aux_sym_340 A}
    {a : ι → aux_sym_340 A} (hb : ∀ k, AuxNs295 φ M q δ (b' k) (b k))
    (ha : ∀ i, AuxNs295 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).aux_sym_6549 ≤ R)
    (ra' : ∀ i, (a' i).aux_sym_6549 ≤ R)
    (aux_sym_8370 : ∀ k, (b k).aux_sym_6549 ≤ R) (aux_sym_5026 : ∀ i, (a i).aux_sym_6549 ≤ R) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 1 b' a' m).ex F 1 ≤ (aux_sym_5631 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (aux_sym_340.aux_decl_189 N).aux_sym_6549 ≤ R := fun _ => (aux_eq_zero_lem_1255 N).trans_le hR
  have hP : ∀ _ : Unit, (aux_decl_796 N' M q δ).aux_sym_6549 ≤ R := fun _ => le_of_norm_lem_19 hR hq δ
  have hp : (aux_sym_5631 1 (fun _ : Unit => aux_decl_796 N' M q δ) (fun _ : Unit => aux_decl_796 N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [aux_eq_lem_8255, aux_decl_796, aux_eq_lem_7883, aux_eq_lem_7942 F zero_le_one, one_mul]
    exact (exp_log_le_of_norm_lem_7 F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := of_matrix_lem_338 F one_pos b' a' m (fun _ : Unit => aux_sym_340.aux_decl_189 N)
    (fun _ : Unit => aux_sym_340.aux_decl_189 N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := of_matrix_lem_338 F one_pos b a m (fun _ : Unit => aux_decl_796 N' M q δ)
    (fun _ : Unit => aux_decl_796 N' M q δ) 1 hR aux_sym_8370 aux_sym_5026 hP hP
  rw [aux_eq_lem_8255, aux_eq_lem_7942 F zero_le_one, mul_one,
    exp_log_of_matrix_lem F (aux_injective_lem_118 hφ)] at h1
  have h3 := aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (aux_sym_10314.aux_le_lem_863 F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def aux_sym_7087 (R : ℝ) (e' e : aux_sym_340 A) : Prop := ∃ f, e'.AuxNs6408 R f ∧ f.AuxNs1515 e

theorem aux_sym_7087.up {R : ℝ} {e' e : aux_sym_340 A} (h : aux_sym_7087 R e' e) (c : ℝ) :
    aux_sym_7087 R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem aux_sym_7087.mul {R : ℝ} {e' e : aux_sym_340 A} {f' f : aux_sym_340 B} (h : aux_sym_7087 R e' e) (h' : aux_sym_7087 R f' f) :
    aux_sym_7087 R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def auxDef_4704 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → AuxNs119) (δ R : ℝ) (e' : aux_sym_340 B)
    (e : aux_sym_340 A) : Prop :=
  ∃ f' f, e'.aux_sym_7606 f' ∧ AuxNs295 φ M q δ f' f ∧ aux_sym_7087 R f e ∧ f'.aux_sym_6549 ≤ R ∧ f.aux_sym_6549 ≤ R

theorem exp_log_le_of_matrix_lem_9 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → AuxNs119} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → aux_sym_340 B} {a' : ι → aux_sym_340 B} {b : κ → aux_sym_340 A}
    {a : ι → aux_sym_340 A} (hb : ∀ k, auxDef_4704 φ M q δ R (b' k) (b k))
    (ha : ∀ i, auxDef_4704 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (aux_sym_5631 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (aux_sym_5631 1 b a m).ex F 1 := by
  choose h_step_31102 fb hb1 hb2 h_step_52102 h_step_34045 h_step_53896 using hb
  choose fa' fa aux_sym_4153 aux_sym_2090 aux_sym_8664 ha4 h_step_47245 using ha
  choose gb h_step_30172 h_step_34718 using h_step_52102
  choose ga h_step_33918 h_step_35420 using aux_sym_8664
  have e1 := aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (s := 1) hb1 aux_sym_4153 m) one_pos
  have e2 := exp_log_le_of_matrix_lem_3 F hφ hR hq hb2 aux_sym_2090 h_step_34045 ha4 h_step_53896 h_step_47245 m
  have aux_sym_7858 := exp_log_le_of_matrix_lem_7 F (s := 1) one_pos hR h_step_30172 h_step_33918 m
  have aux_sym_755 := le_of_matrix_lem_90 F (s := 1) one_pos h_step_34718 h_step_35420 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (aux_sym_7858.trans
    (mul_le_mul_of_nonneg_right aux_sym_755 (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (aux_sym_10314.aux_le_lem_863 F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem eq_of_finset_lem_430 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem eq_of_finset_lem_59 {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end aux_sym_4249.AuxNs65.AuxNs5422
