module

public import Proofs.Measure.MeasureIntegralMatrix6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

private theorem dist_eq_lem_147 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : aux_sym_10020.aux_sym_5591 n n' a) (hb : aux_sym_10020.aux_sym_5591 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + aux_sym_2804 n ^ 2 + 2 * (aux_sym_6129 n a - aux_sym_6129 n b) := by
  rw [dist_lem, dist_lem, aux_eq_lem_15214, aux_sym_876 _ b, aux_sym_10020.aux_sym_5591.aux_lem_27896 h ha hb, aux_sym_876 b a, aux_sym_876 n, aux_sym_876 n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η l : ℝ}

private theorem aux_lem_5419 (η l : ℝ) (_ : ℕ) : aux_sym_5666 p (aux_sym_6937 η l) := aux_sym_9561 η l
private theorem aux_lem_4285 (η l : ℝ) (_ : ℕ) : aux_sym_5666 p (1 - aux_sym_6937 η l) := (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1

private theorem eq_zero_of_zmod_lem_30 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ j)} (hL : AuxNs2909 L) :
    AuxStruct245 D η l j L ⊞₂ aux_sym_8376 D η l j L = aux_sym_9505 W L ∧ aux_sym_6129 (AuxStruct245 D η l j L) (aux_sym_8376 D η l j L) = 0 := by
  have cases : ∀ μ, aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := fun μ => by by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h]
  obtain ⟨add, -, prod⟩ := integral_finset_eq_of_zmod_lem (D := D) (aux_lem_4285 η l) (aux_lem_5419 η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← aux_sym_10185 (D := D) hL]
    refine congrArg (nnreal_aux_3 D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 (aux_sym_352 E E'))
private def aux_sym_1898 (E E' : aux_sym_1797 → ZMod (p ^ (n + 1))) : aux_sym_1797 → ZMod (p ^ (n + 1)) := zmodDef_204 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem eq_of_zmod_lem_97 (E E' : aux_sym_1797 → ZMod (p ^ (n + 1))) : aux_sym_1898 E E' = aux_sym_1898 E' E := by
  refine funext fun ω => (zmod_bijective_lem_5 _).1 (funext fun i => ?_)
  refine (congrFun (aux_eq_lem_1304 E E' _ i.2) ω).trans (.trans ?_ (congrFun (aux_eq_lem_1304 E' E _ i.2) ω).symm)
  simp [aux_sym_4010, add_comm]

include hE
omit [W.IsDense] in
private theorem aux_lem_20359 : AuxNs2909 (aux_sym_352 (aux_sym_1898 E E') E') ∧ AuxNs2909 (aux_sym_352 (aux_sym_1898 E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  exact ⟨aux_lem_13825 _ hE, eq_of_zmod_lem_97 E E' ▸ aux_lem_13825 _ (aux_sym_3104.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem aux_eq_lem_4754 : zmodFinsetDef_2 W _ ![E, E'] = zmodFinsetDef_2 W _ ![aux_sym_1898 E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  rw [eq_of_zmod_lem_97]
  refine .trans ?_ ((aux_lem_18812 E' E (1 : ZMod p)).aux_sym_3289 (aux_lem_21941.2 (aux_sym_3104.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [zmodFinsetDef_2, zmodFinsetDef_2, finset_eq_lem_70, finset_eq_lem_70, aux_sym_7494]
  rfl

private theorem aux_eq_zero_lem_1952 {𝒦 : Set W.M.F} (h_step_11735 : AuxNs2004 D ![E, E'] 𝒦) : ∃ Y', aux_sym_8376 D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, aux_sym_34 E x → aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' x) ∧
    aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' (AuxStruct245 D η l _ (aux_sym_1898 E E')) := by
  obtain ⟨T, -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := aux_sym_3104.1 (aux_lem_20359 hE).1
  have h₃₁ := (aux_sym_3104.1 (aux_lem_20359 hE).2).2.2
  have aux_sym_4386 : AuxStruct273 (aux_sym_8376 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_5419 η l)
  have aux_sym_10119 : AuxStruct273 (AuxStruct245 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_4285 η l)
  have ker : ∀ ω ω', aux_sym_352 E E' ω = aux_sym_352 E E' ω' ↔ aux_sym_352 (aux_sym_1898 E E') E' ω = aux_sym_352 (aux_sym_1898 E E') E' ω' := fun ω ω' => by
    have := (aux_lem_18812 E E' (1 : ZMod p)).aux_decl_255 ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, AuxNs3846 z ∧ B.aux_sym_7508 z := fun z hz => ⟨h_step_11735.aux_sym_3123 z hz, ((h_step_11735.fix z hz).mono (Z' := aux_sym_352 E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have aux_sym_1612 : aux_sym_8376 D η l _ E ∈ 𝒦 ∧ aux_sym_8376 D η l _ E' ∈ 𝒦 := ⟨h_step_11735.nnreal_aux_3 (aux_lem_5419 η l) 0, h_step_11735.nnreal_aux_3 (aux_lem_5419 η l) 1⟩
  have aux_sym_10237 : AuxStruct245 D η l _ E ∈ 𝒦 ∧ AuxStruct245 D η l _ E' ∈ 𝒦 := ⟨h_step_11735.nnreal_aux_3 (aux_lem_4285 η l) 0, h_step_11735.nnreal_aux_3 (aux_lem_4285 η l) 1⟩
  have mF : aux_sym_9505 W E ∈ 𝒦 := (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₁).1 ▸ h_step_11735.flat.box _ aux_sym_10237.1 _ aux_sym_1612.1
  have aux_sym_9701 := h_step_11735.flat.box _ mF _ aux_sym_10237.2
  have sum : aux_sym_8376 D η l _ E' ⊞₂ (aux_sym_9505 W E ⊞₂ AuxStruct245 D η l _ E') = B.top W := by
    rw [aux_sym_7494, h_step_11735.flat.aux_lem_58 mF aux_sym_10237.2 aux_sym_1612.2, (eq_zero_of_zmod_lem_30 h₂).1, hB.top, (aux_sym_9780 h₁₂).1]
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934⟩ := aux_sym_158 (on _ aux_sym_1612.2) (on _ aux_sym_9701) sum
  simp only [aux_sym_2786.aux_sym_6701] at aux_sym_10934
  refine ⟨_, aux_sym_2786, fun x hx => (aux_sym_10934 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (aux_sym_10934 x (on x hx).2).2 ?_, (aux_sym_10934 _ (((aux_sym_10119.eqv.aux_sym_35 h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := aux_lem_27896 x (aux_sym_9505 W E) (AuxStruct245 D η l _ E')
    rw [aux_sym_876 x (AuxStruct245 ..), aux_eq_zero_lem_338 h₁₂.symm (aux_sym_10119.aux_sym_3123 _ h₂) (aux_sym_10119.eqv.aux_sym_35 h₂) hx] at this
    rw [hB.top, (aux_eq_zero_lem_205 h₁₂ hx).1, aux_sym_876 x (aux_sym_8376 ..), aux_eq_zero_lem_338 h₁₂.symm (aux_sym_4386.aux_sym_3123 _ h₂) (aux_sym_4386.eqv.aux_sym_35 h₂) hx]
    linarith
  · rw [← sum, h_step_11735.flat.add _ aux_sym_1612.2 _ aux_sym_9701 _ hx]
  ·
    obtain ⟨h_step_50515, h'⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_20359 hE).1)
    have aux_sym_8686 : ∀ {Z : aux_sym_1797 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (aux_sym_1898 E E') Z → aux_sym_34 Z y →
        aux_sym_6129 (AuxStruct245 D η l _ (aux_sym_1898 E E')) y = 0 := fun h => aux_eq_zero_lem_338 h (aux_sym_10119.aux_sym_3123 _ h₃) (aux_sym_10119.eqv.aux_sym_35 h₃)
    have aux_sym_3472 : AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ AuxStruct245 D η l _ E' = AuxStruct245 D η l _ E ⊞₂ AuxStruct245 D η l _ E' := by
      rw [AuxStruct245, aux_sym_1898]
      exact of_nnreal_lem_185 _ hE (aux_lem_4285 η l)
    have e₁ : aux_sym_6129 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (B.top W) = aux_sym_2804 (AuxStruct245 D η l _ (aux_sym_1898 E E')) ^ 2 := by
      have h_step_4358 : AuxStruct245 D η l _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.nnreal_aux_3 (aux_lem_4285 η l) 0
      have mY' : aux_sym_8376 D η l _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.nnreal_aux_3 (aux_lem_5419 η l) 0
      have top : B.top W = aux_sym_9505 W (aux_sym_352 (aux_sym_1898 E E') E') :=
        hB.top.trans (aux_eq_lem_12077 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (aux_eq_zero_lem_205 h₃₂ (aux_sym_10119.eqv.aux_sym_35 h₃)).1,
        ← (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ h_step_4358 _ mY' _ h_step_4358, aux_sym_2604,
        (eq_zero_of_zmod_lem_30 h₃).2, add_zero]
    have e₂ := aux_lem_27896 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (aux_sym_8376 D η l _ E) (AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ AuxStruct245 D η l _ E')
    have e₃ := aux_lem_27896 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (AuxStruct245 D η l _ (aux_sym_1898 E E')) (AuxStruct245 D η l _ E')
    rw [aux_sym_2604, aux_sym_8686 h₃₂ (aux_sym_10119.eqv.aux_sym_35 h₂)] at e₃
    rw [aux_sym_8686 h₃₁ (aux_sym_4386.eqv.aux_sym_35 h₁)] at e₂
    rw [e₁, aux_sym_8686 h₃₂ (aux_sym_4386.eqv.aux_sym_35 h₂), ← (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₁).1, aux_sym_7494 (AuxStruct245 D η l _ E),
      h_step_11735.flat.aux_lem_58 aux_sym_1612.1 aux_sym_10237.1 aux_sym_10237.2, ← aux_sym_3472]
    linarith

private theorem dist_le_of_nnreal_lem_77 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : aux_sym_34 E x) :
    (aux_sym_2804 (c • aux_sym_8376 D η l _ E) - aux_sym_2804 x) ^ 2 + aux_sym_2804 (c • AuxStruct245 D η l _ (aux_sym_1898 E E')) ^ 2 + aux_sym_2804 (ϱ • aux_sym_8376 D η l _ E') ^ 2 ≤
      dist ((c • AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ (c • aux_sym_8376 D η l _ E ⊞₂ ϱ • aux_sym_8376 D η l _ E')) ⊞₂ t • zmodFinsetDef_2 W _ ![E, E'])
        (x ⊞₂ t • zmodFinsetDef_2 W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := aux_sym_3104.1 (aux_lem_20359 hE).1
  have h₃₁ := (aux_sym_3104.1 (aux_lem_20359 hE).2).2.2
  have aux_sym_4386 : AuxStruct273 (aux_sym_8376 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_5419 η l)
  have aux_sym_10119 : AuxStruct273 (AuxStruct245 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_4285 η l)
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D (aux_lem_21941.2 hE)
  obtain ⟨Y', aux_sym_2786, aux_sym_5175, h_step_31588, h_step_37998⟩ := aux_eq_zero_lem_1952 (η := η) (l := l) hE h_step_11735
  have aux_sym_2786 := aux_lem_20007 aux_sym_2786 ϱ
  have aux_sym_10198 := (h_step_37998.smul c).aux_lem_238 ϱ
  have aux_sym_9633 := ((aux_sym_5175 _ (aux_sym_4386.eqv.aux_sym_35 h₁)).smul c).aux_lem_238 ϱ
  have h_step_55193 := ((h_step_31588 _ h_step_11735.aux_sym_3289).smul t).aux_lem_238 ϱ
  have aux_sym_3843 := (aux_sym_5175 x hx).aux_lem_238 ϱ
  have aux_sym_874 := aux_sym_10198.box aux_sym_2786 aux_sym_9633
  have aux_sym_8686 : ∀ {Z : aux_sym_1797 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → aux_sym_34 Z y → aux_sym_6129 (ϱ • aux_sym_8376 D η l _ E') y = 0 :=
    fun h hy => by rw [aux_sym_1725, aux_eq_zero_lem_338 h.symm (aux_sym_4386.aux_sym_3123 _ h₂) (aux_sym_4386.eqv.aux_sym_35 h₂) hy, mul_zero]
  have aux_sym_5426 := (aux_lem_5172 _).1.smul c _ (aux_sym_10119.eqv.aux_sym_35 h₃)
  have aux_sym_4598 := (aux_lem_5172 _).1.smul c _ (aux_sym_4386.eqv.aux_sym_35 h₁)
  rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 aux_sym_10198 aux_sym_9633, aux_sym_7494 _ (t • _), ← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 h_step_55193 aux_sym_874, aux_sym_7494 (t • _),
    dist_eq_lem_147 aux_sym_2786 (aux_sym_874.box aux_sym_2786 h_step_55193) (aux_sym_3843.box aux_sym_2786 h_step_55193), aux_sym_874.aux_eq_lem_12972 aux_sym_2786 h_step_55193, aux_sym_3843.aux_eq_lem_12972 aux_sym_2786 h_step_55193,
    aux_sym_10198.aux_eq_lem_12972 aux_sym_2786 aux_sym_9633, aux_sym_8686 h₃₂ aux_sym_5426, aux_sym_8686 h₁₂ aux_sym_4598, aux_sym_8686 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨h_step_50515, h'⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_20359 hE).2)
  have aux_sym_10237 : c • AuxStruct245 D η l _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.flat.smul c _ (h'.nnreal_aux_3 (aux_lem_4285 η l) 0)
  have aux_sym_1612 : c • aux_sym_8376 D η l _ E ∈ h_step_50515 := h'.flat.smul c _ (h'.nnreal_aux_3 (aux_lem_5419 η l) 1)
  have mQ : t • aux_sym_6141 W _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.flat.smul t _ (h'.aux_sym_6817 0)
  have aux_sym_8069 : t • aux_sym_6141 W _ E ∈ h_step_50515 := h'.flat.smul t _ (h'.aux_sym_6817 1)
  have aux_sym_3294 := (aux_lem_5172 _).1.smul t _ (of_zmod_lem_9 (W := W) h₃).2
  have aux_sym_6520 := (aux_lem_5172 _).1.smul t _ (of_zmod_lem_9 (W := W) h₁).2
  have split : t • zmodFinsetDef_2 W _ ![E, E'] = t • aux_sym_6141 W _ (aux_sym_1898 E E') ⊞₂ t • aux_sym_6141 W _ E := by
    rw [aux_eq_lem_4754 hE, zmodFinsetDef_2, finset_eq_lem_70, aux_sym_7451]
    rfl
  have h_step_28289 := h'.flat.box _ aux_sym_10237 _ mQ
  rw [split, h'.flat.aux_eq_lem_10110 aux_sym_10237 aux_sym_1612 mQ aux_sym_8069, aux_sym_7494 x, ← (dist_eq_lem_62 h₃₁ (h'.aux_sym_3123 _ mQ) aux_sym_3294 aux_sym_6520 hx).2,
    (dist_eq_lem_155 h₃₁ (h'.aux_sym_3123 _ h_step_28289) (h'.aux_sym_3123 _ mQ) (h'.aux_sym_3123 _ (h'.flat.box _ h_step_28289 _ mQ)) ((aux_lem_5172 _).1.box _ aux_sym_5426 _ aux_sym_3294) aux_sym_3294
      ((aux_lem_5172 _).1.box _ aux_sym_4598 _ aux_sym_6520) ((aux_lem_5172 _).1.box _ aux_sym_6520 _ hx)).1, aux_sym_7494 (c • AuxStruct245 ..), dist_comm,
    dist_eq_lem_127, add_comm, add_le_add_iff_left, aux_sym_7494, ← dist_eq_lem_127 (t • aux_sym_6141 W _ E) x,
    ← dist_eq_lem_127 (t • aux_sym_6141 W _ E) (c • aux_sym_8376 ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : aux_sym_5591 p η l) {G : aux_sym_6687 W (n + 1)} (hG : aux_sym_8606 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
include h hG h_step_2350
private theorem aux_lem_6647 : aux_sym_7087 (zmodFinsetDef_2 W _ ![E, E']) (c • aux_sym_9505 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ (c • aux_sym_8376 D η l _ E ⊞₂ ϱ • aux_sym_8376 D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 (aux_lem_20359 hE).1).1
  have line : aux_sym_4010 (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [aux_sym_4010, ZMod.val_one]
  have hL : AuxNs2909 fun ω => E ω + E' ω := line ▸ (aux_sym_3104.1 (aux_lem_14401 (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, aux_sym_5666 p 1 := fun _ => aux_sym_5666.const 1
  have aux_sym_8653 : ∀ L, AuxNs2909 L → nnreal_aux_3 D (n + 1) (c • fun _ => 1) L = c • aux_sym_9505 W L := fun L hL => by
    rw [(integral_finset_eq_of_zmod_lem one one c hL).2.1, aux_sym_10185 hL]
  have aux_sym_7699 : nnreal_aux_3 D (n + 1) (ϱ • fun _ => aux_sym_6937 η l) E' = ϱ • aux_sym_8376 D η l _ E' :=
    (integral_finset_eq_of_zmod_lem (aux_lem_5419 η l) (aux_lem_5419 η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, aux_sym_5666 p γ → ∀ i, aux_sym_5666 p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.aux_sym_9678
  have aux_sym_7565 := fun x y => aux_lem_27523 (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (aux_lem_5419 η l 0))
    (x := x) (y := y)
  specialize aux_sym_7565 (c • aux_sym_9505 W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show aux_sym_8286 (p := p) E E' (1 : ZMod p) = E' from rfl, aux_sym_8653 _ hL, aux_sym_7699, ← aux_sym_1898, aux_sym_8653 _ h₃] at aux_sym_7565
  have aux_sym_3679 := aux_sym_7565 ((aux_lem_5172 _).1.smul c _ (aux_sym_9660 hL.1)) ((aux_lem_5172 _).1.smul ϱ _ (hG.aux_sym_2841.eqv.aux_sym_35 h₂))
    (aux_sym_7087.aux_sym_169 _ _) ((hG.aux_sym_3679 E' h₂).smul ϱ)
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_20359 hE).1)
  have aux_sym_1612 : aux_sym_8376 D η l _ (aux_sym_1898 E E') ∈ 𝒦 ∧ aux_sym_8376 D η l _ E' ∈ 𝒦 := h_step_11735.mem_of_zmod_nnreal_lem_5 (aux_lem_5419 η l)
  have aux_sym_10237 : AuxStruct245 D η l _ (aux_sym_1898 E E') ∈ 𝒦 := (h_step_11735.mem_of_zmod_nnreal_lem_5 (aux_lem_4285 η l)).1
  have aux_sym_3472 : aux_sym_8376 D η l _ (aux_sym_1898 E E') ⊞₂ aux_sym_8376 D η l _ E' = aux_sym_8376 D η l _ E ⊞₂ aux_sym_8376 D η l _ E' := by
    rw [aux_sym_8376, aux_sym_1898]
    exact of_nnreal_lem_185 _ hE (aux_lem_5419 η l)
  have flat : c • aux_sym_8376 D η l _ E ⊞₂ ϱ • aux_sym_8376 D η l _ E' = c • aux_sym_8376 D η l _ (aux_sym_1898 E E') ⊞₂ ϱ • aux_sym_8376 D η l _ E' := by
    rw [← add_tsub_cancel_of_le h_step_2350, ← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262, ← aux_sym_7451, ← aux_sym_7451, aux_sym_3472]
  rw [flat, ← h_step_11735.flat.aux_lem_58 (h_step_11735.flat.smul c _ aux_sym_10237) (h_step_11735.flat.smul c _ aux_sym_1612.1) (h_step_11735.flat.smul ϱ _ aux_sym_1612.2), ← aux_sym_7451,
    (eq_zero_of_zmod_lem_30 h₃).1]
  exact aux_sym_3679

theorem aux_sym_8606.aux_le_lem_10522 {x : W.M.F} (hx : aux_sym_34 E x) :
    aux_sym_6129 (c • aux_sym_9505 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ aux_sym_2804 (c • G E) * aux_sym_2804 x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 (aux_lem_20359 hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.aux_sym_4519 h₁ fun a => Equiv.addRight a
  have aux_sym_3399 := ge_of_tendsto' ((tendsto_nhds_lem_101 _ _ _).pow 2) fun t => dist_le_of_nnreal_lem_77 (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (aux_lem_6647 hE h hG h_step_2350).aux_eq_lem_4816] at aux_sym_3399
  replace aux_sym_3399 := aux_sym_3399.trans (pow_le_pow_left₀ (aux_le_lem_8617 _ _ _) (dist_le_lem_277 _ _ _) 2)
  have aux_sym_4386 : ∀ L, AuxNs2909 L → aux_sym_2804 (aux_sym_8376 D η l _ L) = aux_sym_2804 (G E) := fun L hL => by
    rw [← (hG.aux_sym_3679 L hL).aux_decl_3.2.1, ← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), hG.aux_sym_9005 h hL, hG.aux_sym_9005 h h₁]
  have h_step_46425 : aux_sym_2804 (aux_sym_9505 W fun ω => E ω + E' ω) ^ 2 = aux_sym_2804 (AuxStruct245 D η l _ (aux_sym_1898 E E')) ^ 2 + aux_sym_2804 (G E) ^ 2 := by
    have := aux_eq_lem_15214 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (aux_sym_8376 D η l _ (aux_sym_1898 E E'))
    rw [(eq_zero_of_zmod_lem_30 h₃).1, (eq_zero_of_zmod_lem_30 h₃).2, aux_sym_4386 _ h₃, aux_eq_lem_12804 h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (aux_eq_lem_12804 hL.1).trans (hL.H.trans this)
  have aux_sym_8686 : aux_sym_6129 (aux_sym_9505 W fun ω => E ω + E' ω) (G E') = 0 :=
    aux_eq_zero_lem_338 ind (aux_lem_13361 hL.1) (aux_sym_9660 hL.1) (hG.aux_sym_2841.eqv.aux_sym_35 h₂)
  rw [dist_lem, aux_eq_lem_15214, aux_sym_3973, aux_sym_8686] at aux_sym_3399
  simp only [aux_eq_lem_14871, mul_pow, h_step_46425, aux_sym_4386 _ h₁, aux_sym_4386 _ h₂, (hG.aux_sym_3679 E' h₂).aux_decl_3.2.1] at aux_sym_3399 ⊢
  nlinarith

end aux_sym_4249.aux_sym_1256
