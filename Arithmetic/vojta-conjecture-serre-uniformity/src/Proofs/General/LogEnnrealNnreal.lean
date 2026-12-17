module

public import Proofs.Matrix.MatrixLogEnnrealEq3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279}

def AuxNs1531 (u : AuxNs199 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.aux_decl_72),
    aux_sym_205 (aux_sym_10033.aux_sym_3244 U) (aux_lem_25029 fun j => aux_lem_27599 (hU j)) = u ∧ ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j)) = h

theorem AuxNs1531.aux_sym_256 : AuxNs1531 (0 : AuxNs199 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, aux_eq_zero_lem_1107 _, by simp⟩

theorem AuxNs1531.aux_sym_302 {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) :
    AuxNs1531 (aux_sym_205 U (aux_lem_27599 hU)) (Real.binEntropy (aux_sym_3844.aux_sym_6360 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, aux_eq_lem_16480 (aux_eq_lem_13057 U) _ _, by simp⟩

theorem AuxNs1531.add {u u' : AuxNs199 A} {h h' : ℝ} (hu : AuxNs1531 u h) (hu' : AuxNs1531 u' h') : AuxNs1531 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', aux_eq_lem_16480 (aux_eq_lem_9513 U U') _ _,
    Fintype.sum_sum_type _⟩

theorem AuxNs1531.aux_lem_143 {u : AuxNs199 A} {h : ℝ} (hu : AuxNs1531 u h) (n : ℕ) : AuxNs1531 (n • u) (n * h) := by
  induction n with
  | zero => simpa using AuxNs1531.aux_sym_256
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem AuxNs231.aux_le_lem_97 {a b u t : AuxNs199 A} {v h : ℝ} (aux_sym_9255 : AuxNs231 a b v) (hu : AuxNs1531 u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, aux_sym_6589⟩ := aux_sym_9255
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using AuxNs199.aux_sym_294 with | _ θ T hT
  obtain ⟨f, hf⟩ := aux_iff_lem_71.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := AuxNs23.aux_le_lem_8703 ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem aux_eq_lem_661 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem AuxNs231.aux_le_lem_8007 {a b u t c : AuxNs199 A} {v h : ℝ} (aux_sym_9255 : AuxNs231 a b v) (hu : AuxNs1531 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := AuxNs231.aux_sym_169 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((aux_sym_9255.aux_lem_143 n).add hw).aux_le_lem_97 (t := n • t) (hu.aux_lem_143 n) ?_
    have h₁ := aux_eq_lem_661 e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev AuxStruct114 (A : aux_sym_279) : Type 1 := Algebra.GrothendieckAddGroup (AuxNs199 A)
abbrev aux_sym_8744 : AuxNs199 A →+ AuxStruct114 A := Algebra.GrothendieckAddGroup.of

theorem aux_iff_lem_267 {a b : AuxNs199 A} : aux_sym_8744 a = aux_sym_8744 b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (AuxNs199 A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def AuxNs718 (x : AuxStruct114 A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, AuxNs231 a b v ∧ AuxNs1531 u h ∧ x = aux_sym_8744 b + aux_sym_8744 u - (aux_sym_8744 a + aux_sym_8744 t) ∧ γ ≤ v - h

theorem AuxNs718.aux_sym_256 : AuxNs718 (0 : AuxStruct114 A) 0 := ⟨0, 0, 0, 0, 0, 0, .aux_sym_256, .aux_sym_256, by simp, by simp⟩

theorem AuxNs718.add {x y : AuxStruct114 A} {γ δ : ℝ} (hx : AuxNs718 x γ) (hy : AuxNs718 y δ) : AuxNs718 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem AuxNs718.aux_lem_143 {x : AuxStruct114 A} {γ : ℝ} (hx : AuxNs718 x γ) (n : ℕ) : AuxNs718 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using AuxNs718.aux_sym_256
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem AuxNs718.aux_decl_385 {a b : AuxNs199 A} {v : ℝ} (h : AuxNs231 a b v) : AuxNs718 (aux_sym_8744 b - aux_sym_8744 a) v :=
  ⟨a, b, 0, 0, v, 0, h, .aux_sym_256, by simp, by simp⟩

theorem AuxNs718.aux_sym_2695 {u : AuxNs199 A} {h : ℝ} (hu : AuxNs1531 u h) : AuxNs718 (aux_sym_8744 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .aux_sym_256, hu, by simp, by simp⟩

theorem AuxNs718.aux_sym_191 (t : AuxNs199 A) : AuxNs718 (-aux_sym_8744 t) 0 := ⟨0, 0, 0, t, 0, 0, .aux_sym_256, .aux_sym_256, by simp, by simp⟩

theorem AuxNs718.aux_le_lem_99 {γ : ℝ} (h : AuxNs718 (0 : AuxStruct114 A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, aux_iff_lem_267] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.aux_le_lem_8007 h₂ e]

end aux_sym_4249.AuxNs5466
