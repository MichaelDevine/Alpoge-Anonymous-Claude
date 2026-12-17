import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.MvPolynomial.MvpolyMatrixComplex56
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.MvpolyComplexNs15
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673

section aux_sym_4681
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def aux_sym_1926 (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def aux_sym_6736 (o : κ) : Prop := ∃ z q, aux_sym_1926 P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def aux_sym_7689 (o : κ) : Prop := ∀ z q, aux_sym_1926 P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def AuxNs2754 (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def aux_sym_4211 : Prop := ∀ z c q, aux_sym_1926 P A z c q → AuxNs2754 F c q
def aux_sym_3156 (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def aux_sym_2849 (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, aux_sym_3156 F c q w → (∀ j, w (J j) = 0) → w = 0
def aux_sym_9861 (n : ℕ) : Prop := ∀ c q, AuxNs2754 F c q → aux_sym_2849 F n c q
def aux_sym_1902 (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ aux_sym_6736 P A Q o ∧ aux_sym_7689 P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ aux_sym_4211 P A F ∧ aux_sym_9861 F n
def aux_sym_5882 (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ aux_sym_1902 P A ν b n o
end aux_sym_4681

theorem aux_iff_lem_1374 (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, aux_sym_5882 P (Fin b) b n (0 : Fin (M + 1))) ↔ aux_sym_5292 b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, aux_sym_1252, aux_sym_8663⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, aux_sym_1252,
      fun c q h => (aux_sym_8663 c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, aux_sym_1252, aux_sym_8663⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, aux_sym_1252,
      fun c q h => (aux_sym_8663 c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def aux_sym_8188 (Γ : AuxStruct232) {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  aux_sym_3715 (Γ.aux_sym_9982 κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : AuxStruct232} {ι κ ν : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] [∀ a, aux_decl_845 (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem aux_lem_20243 {Δ : AuxStruct232} {σ : Δ.α → Γ.α} (μ : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ A) {j : ∀ x, κ (σ x)} (hj : AuxStruct54 Δ j) :
    aux_sym_3715 Δ fun x => A (σ x) (j x) := by
  have m := aux_sym_9982 K μ hj
  unfold aux_sym_8188 at h
  have a := aux_sym_10818 K m h
  exact a
theorem aux_lem_19212 {Δ : AuxStruct232} {σ : Δ.α → Γ.α} (μ : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ A) : aux_sym_8188 Δ fun x => A (σ x) := by
  have m := aux_decl_406 K μ (aux_sym_3 K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := aux_lem_31704 K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := aux_lem_20243 K m h d
  exact a
theorem aux_sym_781 (h : aux_sym_8188 Γ A) (hc : AuxStruct54 Γ c) : aux_sym_3715 Γ fun a => A a (c a) := aux_lem_20243 K (aux_sym_7666 K) h hc
theorem mvpoly_complex_le_lem_10 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hb : aux_sym_4937 Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, aux_sym_8188 Δ A → aux_sym_4950 Δ fun x => Φ (σ x) (A x)) :
    aux_sym_4950 Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := aux_lem_26799 K (option_lem_11 K t) hb
  have e := ((K.aux_sym_5331 Γ ι t).1 b hb).1
  refine aux_decl_314 (aux_lem_33366 K y t' (Φ := fun a x => Φ a fun j => aux_decl_339 (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => aux_decl_339 (x u j)) ?_
    have m := aux_sym_3 K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := aux_decl_406 K μ m
    have d := aux_lem_31704 K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := of_complex_lem_812 K m hx
    have r := of_complex_lem_195 K x₁ d
    have t₁ := aux_decl_309 K M t
    have b₁ := aux_sym_4826 K M hb
    have a := of_complex_option_lem K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem aux_sym_7956 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hP : aux_sym_3715 Γ P) (hA : aux_sym_8188 Γ A) (hz : aux_sym_3583 Γ z) (hc : AuxStruct54 Γ c) (hq : aux_sym_3583 Γ q) :
    aux_sym_4950 Γ fun a => aux_sym_1926 (P a) (A a) (z a) (c a) (q a) := by
  have a1 := aux_sym_3795 K (aux_sym_8985 K t hP hz)
  have e := aux_sym_8985 K t (aux_sym_781 K hA hc) hz
  have a2 := aux_sym_6 K (aux_sym_3795 K e)
  have a3 := aux_lem_13968 K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := aux_decl_176 K μ e
    have q₁ := aux_sym_415 K μ hq hi
    have p := aux_lem_20243 K μ hA hi
    have t₁ := aux_decl_309 K μ t
    have z₁ := aux_sym_5049 K μ hz
    have a := aux_eq_lem_7934 K (aux_sym_8062 K e₁ q₁) (aux_sym_8985 K t₁ p z₁)
    exact a
  have a := aux_sym_5420 K a1 (aux_sym_5420 K a2 a3)
  exact a
theorem aux_lem_27048 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hP : aux_sym_3715 Γ P) (hA : aux_sym_8188 Γ A) (hQ : aux_sym_8188 Γ Q) (hc : AuxStruct54 Γ c) :
    aux_sym_4950 Γ fun a => aux_sym_6736 (P a) (A a) (Q a) (c a) := by
  have q0 := aux_sym_781 K hQ (option_lem_21 K (Γ := Γ) (ι := ι))
  refine aux_sym_8402 K t (Φ := fun a z => ∃ q, aux_sym_1926 (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := aux_decl_309 K μ t'
  refine aux_sym_8402 K y (Φ := fun u q => aux_sym_1926 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := aux_decl_406 K μ μ'
  have t₁ := aux_decl_309 K M t
  have t₂ := aux_decl_309 K M t'
  have P₁ := aux_sym_10818 K M hP
  have A₁ := aux_lem_19212 K M hA
  have z₁ := aux_sym_5049 K μ' hz
  have c₁ := aux_lem_16437 K M hc
  have q₁ := aux_sym_10818 K M q0
  have a1 := aux_sym_7956 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := aux_lem_13968 K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := aux_sym_6 K (aux_sym_3795 K (aux_sym_415 K m hq hi))
    exact a
  have a3 := aux_sym_6 K (aux_sym_3795 K (aux_sym_8985 K t₂ q₁ hq))
  have a := aux_sym_5420 K a1 (aux_sym_5420 K a2 a3)
  exact a
theorem aux_lem_16152 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (hP : aux_sym_3715 Γ P) (hA : aux_sym_8188 Γ A) (hQ : aux_sym_8188 Γ Q) (hc : AuxStruct54 Γ c) :
    aux_sym_4950 Γ fun a => aux_sym_7689 (P a) (A a) (Q a) (c a) := by
  have q0 := aux_sym_781 K hQ (option_lem_21 K (Γ := Γ) (ι := ι))
  refine aux_lem_8766 K t (Φ := fun a z => ∀ q, aux_sym_1926 (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := aux_decl_309 K μ t'
  refine aux_lem_8766 K y (Φ := fun u q => aux_sym_1926 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := aux_decl_406 K μ μ'
  have t₁ := aux_decl_309 K M t
  have t₂ := aux_decl_309 K M t'
  have P₁ := aux_sym_10818 K M hP
  have A₁ := aux_lem_19212 K M hA
  have Q₁ := aux_lem_19212 K M hQ
  have z₁ := aux_sym_5049 K μ' hz
  have c₁ := aux_lem_16437 K M hc
  have q₁ := aux_sym_10818 K M q0
  have a1 := aux_sym_7956 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := aux_sym_8985 K t₂ q₁ hq
  have a2 := aux_lem_13968 K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := aux_lem_28650 K hi
    have p := aux_lem_20243 K m Q₁ s
    have t₃ := aux_decl_309 K m t₂
    have q₂ := aux_sym_5049 K m hq
    have e₁ := aux_sym_8985 K t₃ p q₂
    have e₂ := aux_sym_415 K m z₁ hi
    have e₃ := aux_decl_176 K m e
    have a := aux_eq_lem_7934 K e₁ (aux_sym_8062 K e₂ e₃)
    exact a
  have a := aux_decl_375 K a1 a2
  exact a
theorem aux_lem_15463 (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hF : aux_sym_8188 Γ F) (hc : AuxStruct54 Γ c) (hq : aux_sym_3583 Γ q) : aux_sym_4950 Γ fun a => AuxNs2754 (F a) (c a) (q a) :=
  aux_lem_13968 K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := aux_lem_16437 K μ hc
    have d := aux_decl_71 K c₁ hl
    have p := aux_lem_20243 K μ hF d
    have t₁ := aux_decl_309 K μ t'
    have q₁ := aux_sym_5049 K μ hq
    have a := aux_sym_3795 K (aux_sym_8985 K t₁ p q₁)
    exact a
theorem aux_lem_8190 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hP : aux_sym_3715 Γ P) (hA : aux_sym_8188 Γ A) (hF : aux_sym_8188 Γ F) :
    aux_sym_4950 Γ fun a => aux_sym_4211 (P a) (A a) (F a) := by
  refine aux_lem_8766 K t (Φ := fun a z => ∀ c q, aux_sym_1926 (P a) (A a) z c q → AuxNs2754 (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := aux_decl_309 K m₁ t'
  refine aux_lem_13968 K y₁ (Φ := fun u c => ∀ q, aux_sym_1926 (P (σ₁ u)) (A (σ₁ u)) (z u) c q → AuxNs2754 (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := aux_decl_309 K m₂ y₁
  refine aux_lem_8766 K y₂ (Φ := fun u q => aux_sym_1926 (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → AuxNs2754 (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := aux_decl_406 K m₂ m₃
  have M := aux_decl_406 K m₁ M₂
  have t₁ := aux_decl_309 K M t
  have t₂ := aux_decl_309 K M t'
  have t₃ := aux_decl_309 K M t''
  have P₁ := aux_sym_10818 K M hP
  have A₁ := aux_lem_19212 K M hA
  have F₁ := aux_lem_19212 K M hF
  have z₁ := aux_sym_5049 K M₂ hz
  have c₁ := aux_lem_16437 K m₃ hc
  have a1 := aux_sym_7956 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := aux_lem_15463 K t₂ t₃ F₁ c₁ hq
  have a := aux_decl_375 K a1 a2
  exact a
theorem aux_lem_10362 (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hF : aux_sym_8188 Γ F) (hc : AuxStruct54 Γ c) (hq : aux_sym_3583 Γ q) (hw : aux_sym_3583 Γ w) :
    aux_sym_4950 Γ fun a => aux_sym_3156 (F a) (c a) (q a) (w a) :=
  aux_lem_13968 K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := aux_lem_16437 K μ hc
    have d := aux_decl_71 K c₁ hl
    have p := aux_lem_20243 K μ hF d
    have t₁ := aux_decl_309 K μ t'
    have s := aux_lem_21897 K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := aux_decl_406 K μ μ'
      have t₂ := aux_decl_309 K M t'
      have p₂ := aux_sym_10818 K μ' p
      have p₃ := aux_lem_4350 K t₂ p₂ hi
      have q₂ := aux_sym_5049 K M hq
      have e₁ := aux_sym_415 K M hw hi
      have a := aux_sym_8062 K e₁ (aux_sym_8985 K t₂ p₃ q₂)
      exact a
    have a := aux_sym_3795 K s
    exact a
theorem aux_sym_4571 (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hn : aux_sym_4937 Γ n) (hF : aux_sym_8188 Γ F) (hc : AuxStruct54 Γ c) (hq : aux_sym_3583 Γ q) :
    aux_sym_4950 Γ fun a => aux_sym_2849 (F a) (n a) (c a) (q a) := by
  have y := aux_lem_26799 K t' hn
  refine aux_decl_477 K y (Φ := fun a J => ∀ w : κ a → ℂ, aux_sym_3156 (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J aux_sym_5952 => ?_
  have y₁ := aux_decl_309 K μ t'
  refine aux_lem_8766 K y₁ (Φ := fun u w => aux_sym_3156 (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := aux_decl_406 K μ μ'
  have t₂ := aux_decl_309 K M t'
  have t₃ := aux_decl_309 K M t''
  have F₁ := aux_lem_19212 K M hF
  have c₁ := aux_lem_16437 K M hc
  have q₁ := aux_sym_5049 K M hq
  have J₁ := aux_lem_16437 K μ' aux_sym_5952
  have n₁ := aux_lem_29191 K (aux_sym_4826 K M hn)
  have a1 := aux_lem_10362 K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := aux_lem_13968 K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := aux_lem_16437 K m J₁
    have d := aux_lem_20738 K J₂ hj
    have a := aux_sym_3795 K (aux_sym_415 K m hw d)
    exact a
  have a3 := aux_eq_zero_lem_514 K t₂ hw
  have a := aux_decl_375 K a1 (aux_decl_375 K a2 a3)
  exact a
theorem aux_lem_31351 (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hn : aux_sym_4937 Γ n) (hF : aux_sym_8188 Γ F) : aux_sym_4950 Γ fun a => aux_sym_9861 (F a) (n a) := by
  refine aux_lem_13968 K t' (Φ := fun a c => ∀ q, AuxNs2754 (F a) c q → aux_sym_2849 (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := aux_decl_309 K μ t'
  refine aux_lem_8766 K y (Φ := fun u q => AuxNs2754 (F (σ u)) (c u) q → aux_sym_2849 (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := aux_decl_406 K μ μ'
  have t₂ := aux_decl_309 K M t'
  have t₃ := aux_decl_309 K M t''
  have F₁ := aux_lem_19212 K M hF
  have c₁ := aux_lem_16437 K μ' hc
  have n₁ := aux_sym_4826 K M hn
  have a1 := aux_lem_15463 K t₂ t₃ F₁ c₁ hq
  have a2 := aux_sym_4571 K t₂ t₃ n₁ F₁ c₁ hq
  have a := aux_decl_375 K a1 a2
  exact a
theorem aux_lem_2509 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hb : aux_sym_4937 Γ b) (hn : aux_sym_4937 Γ n) (hP : aux_sym_3715 Γ P) (hA : aux_sym_8188 Γ A) (hc : AuxStruct54 Γ c) :
    aux_sym_4950 Γ fun a => aux_sym_1902 (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := option_lem_11 K t
  have p := aux_sym_8804 K t' t''
  have a1 := mvpoly_complex_le_lem_10 K t' o hb (Φ := fun a Q => aux_sym_6736 (P a) (A a) Q (c a) ∧ aux_sym_7689 (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := aux_decl_309 K μ t
    have t₂ := aux_decl_309 K μ t'
    have P₁ := aux_sym_10818 K μ hP
    have A₁ := aux_lem_19212 K μ hA
    have c₁ := aux_lem_16437 K μ hc
    have aux_sym_8407 := aux_lem_27048 K t₁ t₂ P₁ A₁ hQ c₁
    have aux_sym_6691 := aux_lem_16152 K t₁ t₂ P₁ A₁ hQ c₁
    have a := aux_sym_5420 K aux_sym_8407 aux_sym_6691
    exact a
  have a2 := mvpoly_complex_le_lem_10 K t' p hb (Φ := fun a F => aux_sym_4211 (P a) (A a) F ∧ aux_sym_9861 F (n a)) fun Δ σ μ F hF => by
    have t₁ := aux_decl_309 K μ t
    have t₂ := aux_decl_309 K μ t'
    have t₃ := aux_decl_309 K μ t''
    have P₁ := aux_sym_10818 K μ hP
    have A₁ := aux_lem_19212 K μ hA
    have n₁ := aux_sym_4826 K μ hn
    have aux_sym_8407 := aux_lem_8190 K t₁ t₂ t₃ P₁ A₁ hF
    have aux_sym_6691 := aux_lem_31351 K t₂ t₃ n₁ hF
    have a := aux_sym_5420 K aux_sym_8407 aux_sym_6691
    exact a
  have a := aux_sym_5420 K a1 a2
  exact a
theorem aux_lem_19104 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) (t'' : aux_sym_6522 Γ ν) (hb : aux_sym_4937 Γ b) (hn : aux_sym_4937 Γ n) (hP : aux_sym_3715 Γ P) (hc : AuxStruct54 Γ c) :
    aux_sym_4950 Γ fun a => aux_sym_5882 (P a) (ν a) (b a) (n a) (c a) :=
  mvpoly_complex_le_lem_10 K t t' hb (Φ := fun a A => aux_sym_1902 (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := aux_decl_309 K μ t
    have t₂ := aux_decl_309 K μ t'
    have t₃ := aux_decl_309 K μ t''
    have b₁ := aux_sym_4826 K μ hb
    have n₁ := aux_sym_4826 K μ hn
    have P₁ := aux_sym_10818 K μ hP
    have c₁ := aux_lem_16437 K μ hc
    have a := aux_lem_2509 K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end AuxNs2186.MvpolyComplexNs15

open aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673 in
theorem AuxNs2186.MvpolyComplexNs15.aux_lem_32842 (K : aux_sym_4970.AuxStruct245.AuxStruct41) : AuxNs2186.mvpolyComplexDef_24 := by
  intro Γ b n P hb hn hP
  have t := aux_sym_262 K hn
  have a1 := ((K.aux_sym_5331 Γ _ t).2 P hP).2.2
  have a2 := aux_lem_4264 K hb (Φ := fun a M => AuxNs2186.MvpolyComplexNs15.aux_sym_5882 (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := aux_decl_309 K μ t
    have t₂ := aux_sym_262 K hM
    have b₁ := aux_sym_4826 K μ hb
    have t₃ := aux_lem_29191 K b₁
    have n₁ := aux_sym_4826 K μ hn
    have P₁ := aux_sym_10818 K μ hP
    have z : AuxStruct54 Δ fun u => (0 : Fin (M u + 1)) := (aux_iff_lem_1897 K).2 (aux_sym_2745 0)
    have a := AuxNs2186.MvpolyComplexNs15.aux_lem_19104 K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := aux_decl_375 K a1 (aux_decl_314 a2 fun a => AuxNs2186.MvpolyComplexNs15.aux_iff_lem_1374 (b a) (n a) (P a))
  exact a
