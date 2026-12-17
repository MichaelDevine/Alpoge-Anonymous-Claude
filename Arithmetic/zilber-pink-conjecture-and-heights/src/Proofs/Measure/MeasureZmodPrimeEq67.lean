module

public import Proofs.Measure.MeasureIntegralMatrixNeZero3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7087 (aux_sym_169)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_le_lem_277 aux_lem_9289 aux_sym_294)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

private theorem dist_eq_lem_147 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : aux_sym_10020.aux_sym_5591 n n' a) (hb : aux_sym_10020.aux_sym_5591 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + aux_sym_2804 n ^ 2 + 2 * (aux_sym_6129 n a - aux_sym_6129 n b) := by
  rw [dist_lem, dist_lem, aux_eq_lem_15214, aux_sym_876 (a ⊞₂ n) b, aux_sym_10020.aux_sym_5591.aux_lem_27896 h ha hb, aux_sym_876 b a,
    aux_sym_876 b n, aux_sym_876 a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η l : ℝ}

private theorem aux_lem_5419 (η l : ℝ) (_ : ℕ) : aux_sym_5666 p (aux_sym_6937 η l) := by
  exact aux_sym_9561 η l
private theorem aux_lem_4285 (η l : ℝ) (_ : ℕ) : aux_sym_5666 p (1 - aux_sym_6937 η l) := by
  exact (aux_sym_5666.const (p := p) 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
private theorem eq_zero_of_zmod_lem_30 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ j)} (hL : AuxNs2909 L) :
    AuxStruct245 D η l j L ⊞₂ aux_sym_8376 D η l j L = aux_sym_9505 W L ∧ aux_sym_6129 (AuxStruct245 D η l j L) (aux_sym_8376 D η l j L) = 0 := by
  have aux_sym_3145 : ∀ μ, aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  have hs := integral_finset_eq_of_zmod_lem (D := D) (aux_lem_4285 η l) (aux_lem_5419 η l) 1 hL
  rw [AuxStruct245, aux_sym_8376, ← hs.1, hs.2.2, ← aux_sym_10185 hL]
  constructor
  · congr 1
    funext i μ
    rcases aux_sym_3145 μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases aux_sym_3145 μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 (aux_sym_352 E E'))
private def aux_sym_1898 (E E' : aux_sym_1797 → ZMod (p ^ (n + 1))) : aux_sym_1797 → ZMod (p ^ (n + 1)) :=
  zmodDef_204 E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem eq_of_zmod_lem_97 (E E' : aux_sym_1797 → ZMod (p ^ (n + 1))) : aux_sym_1898 E E' = aux_sym_1898 E' E := by
  funext ω
  simp [aux_sym_1898, zmodDef_204, zmodDef_46, aux_sym_623, aux_sym_378, matrixDef_208, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem aux_lem_20359 : AuxNs2909 (aux_sym_352 (aux_sym_1898 E E') E') ∧ AuxNs2909 (aux_sym_352 (aux_sym_1898 E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  refine ⟨aux_lem_13825 ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [eq_of_zmod_lem_97]
  exact aux_lem_13825 ((1 : ZMod p) : OnePoint (ZMod p)) (aux_sym_3104.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem aux_eq_lem_4754 : zmodFinsetDef_2 W _ ![E, E'] = zmodFinsetDef_2 W _ ![aux_sym_1898 E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  rw [eq_of_zmod_lem_97]
  refine Eq.trans ?_ (AuxNs6494.aux_sym_3289 (W := W)
    (aux_lem_18812 E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (aux_lem_21941.2 (aux_sym_3104.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold zmodFinsetDef_2
  rw [finset_eq_lem_70, finset_eq_lem_70]
  exact aux_sym_7494 _ _
private theorem aux_eq_zero_lem_1952 {𝒦 : Set W.M.F} (h_step_11735 : AuxNs2004 D ![E, E'] 𝒦) :
    ∃ Y', aux_sym_8376 D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, aux_sym_34 E x → aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' x) ∧
    aux_sym_10020.aux_sym_5591 (aux_sym_8376 D η l _ E') Y' (AuxStruct245 D η l _ (aux_sym_1898 E E')) := by
  obtain ⟨T, -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := aux_sym_3104.1 (aux_lem_20359 hE).1
  have aux_sym_4386 : AuxStruct273 (aux_sym_8376 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_5419 η l)
  have aux_sym_10119 : AuxStruct273 (AuxStruct245 D η l (n + 1)) := of_nnreal_lem_153 (aux_lem_4285 η l)
  have ker : ∀ ω ω', aux_sym_352 E E' ω = aux_sym_352 E E' ω' ↔
      aux_sym_352 (aux_sym_1898 E E') E' ω = aux_sym_352 (aux_sym_1898 E E') E' ω' := fun ω ω' => by
    have := (aux_lem_18812 E E' (1 : ZMod p)).aux_decl_255 ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, AuxNs3846 z ∧ B.aux_sym_7508 z := fun z hz => ⟨h_step_11735.aux_sym_3123 z hz,
    ((h_step_11735.fix z hz).mono (Z' := aux_sym_352 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have aux_sym_4653 : aux_sym_8376 D η l _ E ∈ 𝒦 := h_step_11735.nnreal_aux_3 (aux_lem_5419 η l) 0
  have h_step_27969 : aux_sym_8376 D η l _ E' ∈ 𝒦 := h_step_11735.nnreal_aux_3 (aux_lem_5419 η l) 1
  have aux_sym_9789 : AuxStruct245 D η l _ E ∈ 𝒦 := h_step_11735.nnreal_aux_3 (aux_lem_4285 η l) 0
  have h_step_31983 : AuxStruct245 D η l _ E' ∈ 𝒦 := h_step_11735.nnreal_aux_3 (aux_lem_4285 η l) 1
  have mF : aux_sym_9505 W E ∈ 𝒦 := (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₁).1 ▸ h_step_11735.flat.box _ aux_sym_9789 _ aux_sym_4653
  have aux_sym_9701 := h_step_11735.flat.box _ mF _ h_step_31983
  have sum : aux_sym_8376 D η l _ E' ⊞₂ (aux_sym_9505 W E ⊞₂ AuxStruct245 D η l _ E') = B.top W := by
    rw [aux_sym_7494, h_step_11735.flat.aux_lem_58 mF h_step_31983 h_step_27969, (eq_zero_of_zmod_lem_30 h₂).1, hB.top, (aux_sym_9780 h₁₂).1]
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934⟩ := aux_sym_158 (on _ h_step_27969) (on _ aux_sym_9701) sum
  simp only [aux_sym_2786.aux_sym_6701] at aux_sym_10934
  have aux_sym_5059 : B.aux_sym_7508 (AuxStruct245 D η l _ (aux_sym_1898 E E')) :=
    ((aux_sym_10119.eqv.aux_sym_35 h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, aux_sym_2786, fun x hx => (aux_sym_10934 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (aux_sym_10934 x (on x hx).2).2 ?_, (aux_sym_10934 _ aux_sym_5059).2 ?_⟩
  · have := aux_lem_27896 x (aux_sym_9505 W E) (AuxStruct245 D η l _ E')
    rw [aux_sym_876 x (AuxStruct245 ..), aux_eq_zero_lem_338 h₁₂.symm (aux_sym_10119.aux_sym_3123 _ h₂) (aux_sym_10119.eqv.aux_sym_35 h₂) hx] at this
    rw [hB.top, (aux_eq_zero_lem_205 h₁₂ hx).1, aux_sym_876 x (aux_sym_8376 ..),
      aux_eq_zero_lem_338 h₁₂.symm (aux_sym_4386.aux_sym_3123 _ h₂) (aux_sym_4386.eqv.aux_sym_35 h₂) hx]
    linarith
  · rw [← sum, h_step_11735.flat.add _ h_step_27969 _ aux_sym_9701 _ hx]
  · obtain ⟨h_step_50515, h'⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_20359 hE).1)
    have aux_sym_8686 : ∀ {Z : aux_sym_1797 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (aux_sym_1898 E E') Z → aux_sym_34 Z y →
        aux_sym_6129 (AuxStruct245 D η l _ (aux_sym_1898 E E')) y = 0 := fun h => aux_eq_zero_lem_338 h (aux_sym_10119.aux_sym_3123 _ h₃) (aux_sym_10119.eqv.aux_sym_35 h₃)
    have aux_sym_3472 : AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ AuxStruct245 D η l _ E' = AuxStruct245 D η l _ E ⊞₂ AuxStruct245 D η l _ E' :=
      of_nnreal_lem_185 _ hE (aux_lem_4285 η l)
    have cS : AuxStruct245 D η l _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.nnreal_aux_3 (aux_lem_4285 η l) 0
    have aux_sym_6838 : aux_sym_8376 D η l _ (aux_sym_1898 E E') ∈ h_step_50515 := h'.nnreal_aux_3 (aux_lem_5419 η l) 0
    have top : B.top W = aux_sym_9505 W (aux_sym_352 (aux_sym_1898 E E') E') :=
      hB.top.trans (aux_eq_lem_12077 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : aux_sym_6129 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (B.top W) = aux_sym_2804 (AuxStruct245 D η l _ (aux_sym_1898 E E')) ^ 2 := by
      rw [top, (aux_eq_zero_lem_205 h₃₂ (aux_sym_10119.eqv.aux_sym_35 h₃)).1, ← (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ aux_sym_6838 _ cS, aux_sym_2604, (eq_zero_of_zmod_lem_30 h₃).2, add_zero]
    have e₂ := aux_lem_27896 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (aux_sym_8376 D η l _ E)
      (AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ AuxStruct245 D η l _ E')
    have e₃ := aux_lem_27896 (AuxStruct245 D η l _ (aux_sym_1898 E E')) (AuxStruct245 D η l _ (aux_sym_1898 E E')) (AuxStruct245 D η l _ E')
    rw [aux_sym_2604, aux_sym_8686 h₃₂ (aux_sym_10119.eqv.aux_sym_35 h₂)] at e₃
    rw [aux_sym_8686 (aux_sym_3104.1 (aux_lem_20359 hE).2).2.2 (aux_sym_4386.eqv.aux_sym_35 h₁)] at e₂
    rw [e₁, aux_sym_8686 h₃₂ (aux_sym_4386.eqv.aux_sym_35 h₂), ← (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h₁).1,
      aux_sym_7494 (AuxStruct245 D η l _ E), h_step_11735.flat.aux_lem_58 aux_sym_4653 aux_sym_9789 h_step_31983, ← aux_sym_3472]
    linarith
private theorem dist_le_of_nnreal_lem_77 (c ϱ t : ℝ≥0) {x : W.M.F} (hx : aux_sym_34 E x) :
    (aux_sym_2804 (c • aux_sym_8376 D η l _ E) - aux_sym_2804 x) ^ 2 + aux_sym_2804 (c • AuxStruct245 D η l _ (aux_sym_1898 E E')) ^ 2 +
      aux_sym_2804 (ϱ • aux_sym_8376 D η l _ E') ^ 2 ≤
      dist ((c • AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ (c • aux_sym_8376 D η l _ E ⊞₂ ϱ • aux_sym_8376 D η l _ E'))
        ⊞₂ t • zmodFinsetDef_2 W _ ![E, E'])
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
  have aux_sym_8686 : ∀ {Z : aux_sym_1797 → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → aux_sym_34 Z y →
      aux_sym_6129 (ϱ • aux_sym_8376 D η l _ E') y = 0 := fun h hy => by
    rw [aux_sym_1725, aux_eq_zero_lem_338 h.symm (aux_sym_4386.aux_sym_3123 _ h₂) (aux_sym_4386.eqv.aux_sym_35 h₂) hy, mul_zero]
  have aux_sym_5426 := (aux_lem_5172 _).1.smul c _ (aux_sym_10119.eqv.aux_sym_35 h₃)
  have aux_sym_4598 := (aux_lem_5172 _).1.smul c _ (aux_sym_4386.eqv.aux_sym_35 h₁)
  rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 aux_sym_10198 aux_sym_9633, aux_sym_7494 _ (t • _), ← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 h_step_55193 aux_sym_874,
    aux_sym_7494 (t • _), dist_eq_lem_147 aux_sym_2786 (aux_sym_874.box aux_sym_2786 h_step_55193) (aux_sym_3843.box aux_sym_2786 h_step_55193),
    aux_sym_874.aux_eq_lem_12972 aux_sym_2786 h_step_55193, aux_sym_3843.aux_eq_lem_12972 aux_sym_2786 h_step_55193, aux_sym_10198.aux_eq_lem_12972 aux_sym_2786 aux_sym_9633, aux_sym_8686 h₃₂ aux_sym_5426, aux_sym_8686 h₁₂ aux_sym_4598,
    aux_sym_8686 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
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
  rw [split, h'.flat.aux_eq_lem_10110 aux_sym_10237 aux_sym_1612 mQ aux_sym_8069, aux_sym_7494 x,
    ← (dist_eq_lem_62 h₃₁ (h'.aux_sym_3123 _ mQ) aux_sym_3294 aux_sym_6520 hx).2,
    (dist_eq_lem_155 h₃₁ (h'.aux_sym_3123 _ h_step_28289) (h'.aux_sym_3123 _ mQ) (h'.aux_sym_3123 _ (h'.flat.box _ h_step_28289 _ mQ))
      ((aux_lem_5172 _).1.box _ aux_sym_5426 _ aux_sym_3294) aux_sym_3294 ((aux_lem_5172 _).1.box _ aux_sym_4598 _ aux_sym_6520)
      ((aux_lem_5172 _).1.box _ aux_sym_6520 _ hx)).1,
    aux_sym_7494 (c • AuxStruct245 ..), dist_comm, dist_eq_lem_127, add_comm, add_le_add_iff_left, aux_sym_7494,
    ← dist_eq_lem_127 (t • aux_sym_6141 W _ E) x, ← dist_eq_lem_127 (t • aux_sym_6141 W _ E) (c • aux_sym_8376 ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : aux_sym_5591 p η l) {G : aux_sym_6687 W (n + 1)} (hG : aux_sym_8606 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
include h hG h_step_2350
private theorem aux_lem_6647 : aux_sym_7087 (zmodFinsetDef_2 W _ ![E, E']) (c • aux_sym_9505 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • AuxStruct245 D η l _ (aux_sym_1898 E E') ⊞₂ (c • aux_sym_8376 D η l _ E ⊞₂ ϱ • aux_sym_8376 D η l _ E')) := by
  have h_step_42058 := (aux_sym_3104.1 hE).2.1
  have h_step_13458 := (aux_sym_3104.1 (aux_lem_20359 hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (aux_sym_3104.1 (aux_lem_14401 hE s1).1).1
  have one : ∀ i, aux_sym_5666 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => aux_sym_5666.const 1
  have hc := aux_lem_27523 (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => aux_sym_6937 η l : ℕ → ℝ → ℝ≥0)) (x := c • aux_sym_9505 W (aux_sym_4010 E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.aux_sym_9678) (fun i => (one i).smul c)
    (fun i => (aux_lem_5419 η l i).smul ϱ) ((aux_lem_5172 _).1.smul c _ (aux_sym_9660 hL.1))
    ((aux_lem_5172 E').1.smul ϱ _ (hG.aux_sym_2841.eqv.aux_sym_35 h_step_42058))
    (by rw [(integral_finset_eq_of_zmod_lem one one c hL).2.1, aux_sym_10185 hL]; exact aux_sym_7087.aux_sym_169 _ _)
    (by
      change aux_sym_7087 (aux_sym_6141 W _ E') _ (nnreal_aux_3 D _ _ E')
      rw [(integral_finset_eq_of_zmod_lem (aux_lem_5419 η l) (aux_lem_5419 η l) ϱ h_step_42058).2.1]
      exact (hG.aux_sym_3679 E' h_step_42058).smul ϱ)
  have h_step_39849 : aux_sym_4010 E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, aux_sym_4010, ZMod.val_one]
  change aux_sym_7087 _ _ (nnreal_aux_3 D _ _ (aux_sym_1898 E E') ⊞₂ nnreal_aux_3 D _ _ E') at hc
  rw [(integral_finset_eq_of_zmod_lem one one c h_step_13458).2.1, aux_sym_10185 h_step_13458,
    (integral_finset_eq_of_zmod_lem (aux_lem_5419 η l) (aux_lem_5419 η l) ϱ h_step_42058).2.1,
    ← (eq_zero_of_zmod_lem_30 (D := D) (η := η) (l := l) h_step_13458).1, h_step_39849] at hc
  refine hc.trans (aux_sym_10229 (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • aux_sym_8376 D η l _ E' = _
  set Y := aux_sym_8376 D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_20359 hE).1)
  obtain ⟨K₂, hK₂⟩ := aux_exists_lem_532 D (aux_lem_21941.2 hE)
  have c₁ : AuxStruct245 D η l _ (aux_sym_1898 E E') ∈ K₁ := (hK₁.mem_of_zmod_nnreal_lem_5 (aux_lem_4285 η l)).1
  have y₁ : Y (aux_sym_1898 E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.mem_of_zmod_nnreal_lem_5 (aux_lem_5419 η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.mem_of_zmod_nnreal_lem_5 (aux_lem_5419 η l)
  have aux_sym_3472 : Y (aux_sym_1898 E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := of_nnreal_lem_185 s1 hE (aux_lem_5419 η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [aux_sym_2792, add_tsub_cancel_of_le h_step_2350]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, aux_sym_7451, k₁.aux_lem_58 (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.aux_lem_58 (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← aux_sym_7451 c, aux_sym_3472,
    aux_sym_7451 c, k₂.aux_lem_58 (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem aux_sym_8606.aux_le_lem_10522 {x : W.M.F} (hx : aux_sym_34 E x) :
    aux_sym_6129 (c • aux_sym_9505 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ aux_sym_2804 (c • G E) * aux_sym_2804 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • aux_sym_9505 W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := aux_lem_6647 hE h hG h_step_2350
  rw [← hu] at hN ⊢
  rw [aux_eq_lem_14871 c, (hG.aux_sym_3679 E (aux_sym_3104.1 hE).1).aux_decl_3.2.1, ← aux_eq_lem_14871 c]
  set a := aux_sym_2804 (c • aux_sym_8376 D η l _ E)
  have key : ∀ y, aux_sym_34 E y → (a - aux_sym_2804 y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((dist_le_of_nnreal_lem_77 hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.aux_eq_lem_4816 y).symm.le.trans (dist_le_lem_277 _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (aux_sym_6129 u x - a * aux_sym_2804 x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (aux_sym_6129 u x - a * aux_sym_2804 x)) = aux_sym_2804 u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((aux_lem_5172 E).1.smul s x hx)
  rw [dist_lem, aux_eq_lem_14871 s x, eq_of_nnreal_lem_359 s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
