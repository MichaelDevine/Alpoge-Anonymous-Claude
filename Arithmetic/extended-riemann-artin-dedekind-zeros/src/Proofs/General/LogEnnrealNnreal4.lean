module

public import Proofs.Matrix.MatrixLogEnnrealEq5

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279}

def AuxNs1531 (u : AuxNs199 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.aux_decl_72),
    aux_sym_205 (aux_sym_10033.aux_sym_3244 U) (aux_lem_25029 fun j => aux_lem_27599 (hU j)) = u ∧
      ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j)) = h

theorem AuxNs1531.aux_sym_256 : AuxNs1531 (0 : AuxNs199 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), aux_eq_zero_lem_1107 _, by simp⟩

theorem AuxNs1531.aux_sym_302 {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) :
    AuxNs1531 (aux_sym_205 U (aux_lem_27599 hU)) (Real.binEntropy (aux_sym_3844.aux_sym_6360 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    aux_eq_lem_16480 (AuxStruct26.Sub.ext fun _ => by rw [aux_sym_10033.aux_iff_lem_857, Unique.forall_iff]) _ _, by simp⟩

theorem AuxNs1531.add {u u' : AuxNs199 A} {h h' : ℝ} (hu : AuxNs1531 u h) (hu' : AuxNs1531 u' h') :
    AuxNs1531 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    aux_eq_lem_16480 (AuxNs5466.aux_eq_lem_9513 U U') _ _, Fintype.sum_sum_type _⟩

theorem AuxNs1531.aux_lem_143 {u : AuxNs199 A} {h : ℝ} (hu : AuxNs1531 u h) (n : ℕ) : AuxNs1531 (n • u) (n * h) := by
  induction n with
  | zero => simpa using AuxNs1531.aux_sym_256
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem AuxNs231.aux_le_lem_97 {a b u t : AuxNs199 A} {v h : ℝ} (aux_sym_9255 : AuxNs231 a b v) (hu : AuxNs1531 u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, aux_sym_6589⟩ := aux_sym_9255
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using AuxNs199.aux_sym_294 with | _ θ T hT
  obtain ⟨f, hf⟩ := aux_iff_lem_71.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : AuxNs23 A _ _ _ _ _).aux_le_lem_8703
  simp only [AuxNs23.aux_sym_5421] at hc
  simp only [AuxNs207.val] at aux_sym_6589
  linarith

theorem aux_eq_lem_661 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem AuxNs231.aux_le_lem_8007 {a b u t c : AuxNs199 A} {v h : ℝ} (aux_sym_9255 : AuxNs231 a b v) (hu : AuxNs1531 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := AuxNs231.aux_sym_169 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((aux_sym_9255.aux_lem_143 n).add hw).aux_le_lem_97 (hu.aux_lem_143 n) (t := n • t) ?_
    have := aux_eq_lem_661 e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev AuxStruct114 (A : aux_sym_279) : Type 1 := Algebra.GrothendieckAddGroup (AuxNs199 A)
abbrev aux_sym_8744 : AuxNs199 A →+ AuxStruct114 A := Algebra.GrothendieckAddGroup.of

theorem aux_iff_lem_267 {a b : AuxNs199 A} : aux_sym_8744 a = aux_sym_8744 b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def AuxNs718 (x : AuxStruct114 A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, AuxNs231 a b v ∧ AuxNs1531 u h ∧ x = aux_sym_8744 b + aux_sym_8744 u - (aux_sym_8744 a + aux_sym_8744 t) ∧ γ ≤ v - h

theorem AuxNs718.aux_sym_256 : AuxNs718 (0 : AuxStruct114 A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, AuxNs231.aux_sym_256, AuxNs1531.aux_sym_256, by simp, by simp⟩

theorem AuxNs718.add {x y : AuxStruct114 A} {γ δ : ℝ} (hx : AuxNs718 x γ) (hy : AuxNs718 y δ) :
    AuxNs718 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, aux_sym_9255, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', h_step_39707, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', aux_sym_9255.add h_step_39707, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem AuxNs718.aux_lem_143 {x : AuxStruct114 A} {γ : ℝ} (hx : AuxNs718 x γ) (n : ℕ) : AuxNs718 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using AuxNs718.aux_sym_256
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem AuxNs718.aux_decl_385 {a b : AuxNs199 A} {v : ℝ} (h : AuxNs231 a b v) : AuxNs718 (aux_sym_8744 b - aux_sym_8744 a) v :=
  ⟨a, b, 0, 0, v, 0, h, AuxNs1531.aux_sym_256, by simp, by simp⟩

theorem AuxNs718.aux_sym_2695 {u : AuxNs199 A} {h : ℝ} (hu : AuxNs1531 u h) : AuxNs718 (aux_sym_8744 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, AuxNs231.aux_sym_256, hu, by simp, by simp⟩

theorem AuxNs718.aux_sym_191 (t : AuxNs199 A) : AuxNs718 (-aux_sym_8744 t) 0 :=
  ⟨0, 0, 0, t, 0, 0, AuxNs231.aux_sym_256, AuxNs1531.aux_sym_256, by simp, by simp⟩

theorem AuxNs718.aux_le_lem_99 {γ : ℝ} (h : AuxNs718 (0 : AuxStruct114 A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', aux_sym_9255, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, aux_iff_lem_267] at e
  obtain ⟨c, hc⟩ := e
  linarith [aux_sym_9255.aux_le_lem_8007 hu hc]

end aux_sym_4249.AuxNs5466
