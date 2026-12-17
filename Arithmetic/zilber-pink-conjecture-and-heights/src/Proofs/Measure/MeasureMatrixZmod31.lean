module

public import Proofs.Measure.MeasureIntegralZmodEq10

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
export _root_.aux_sym_4249.aux_sym_1256.Le (aux_lem_143)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (zmod_bijective_lem_5 aux_eq_lem_11186 aux_lem_10197)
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
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

theorem AuxNs2909.of_zmod_lem_277 {n : ℕ} {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 fun ω (a : Fin 2 × Fin n) => (aux_sym_1611 p a.2 ∘ ![L, L'] a.1) ω :=
  h.aux_sym_2781.comp (aux_lem_18682 ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (zmod_bijective_lem_5 n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem AuxNs3348.aux_eq_lem_3432 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : aux_sym_1797 → R) :
    aux_sym_378 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [aux_sym_378, Fin.sum_univ_two]
namespace AuxNs5555
open AuxNs1518 AuxNs3348
variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
  {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
include h hG
private theorem Lift.aux_sym_3472 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (g : aux_sym_2902 p j) :
    AuxNs1563 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_25787 : ℝ))
      (q (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 g 1))) ∧
    O.aux_sym_8744 (q (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ q' (aux_sym_9634 (aux_sym_53 g 1))) =
      O.aux_sym_8744 (ϱ • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ h_step_25787 • G.up (j + 1) (aux_sym_9634 (aux_sym_53 g 1))) ⊞₂
        (O.Z.F γ (zmodDef_53 (aux_sym_53 g 0)) ⊞₂ O.Z.F γ' (zmodDef_53 (aux_sym_53 g 1))) := by
  have m := hq.aux_sym_4902 h hG g 0
  have m' := hq'.aux_sym_4902 h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := aux_ne_zero_lem_581 g 0
  have d₁ := aux_ne_zero_lem_581 g 1
  rw [O.aux_eq_lem_8526 h hG m.aux_sym_208 m'.aux_sym_208, hq.aux_eq_lem_10386 h hG d₀, hq'.aux_eq_lem_10386 h hG d₁,
    O.of_nnreal_lem_205 h hG (O.aux_lem_24441 h hG g hq.aux_sym_8338 d₀) (O.aux_lem_24441 h hG g hq'.aux_sym_8338 d₁),
    O.aux_eq_lem_8526 h hG ((nnreal_finsupp_lem h hG g 0).smul h hG ϱ).aux_sym_208 ((nnreal_finsupp_lem h hG g 1).smul h hG h_step_25787).aux_sym_208,
    O.eq_of_nnreal_lem_456, O.eq_of_nnreal_lem_456]
private theorem Lift.aux_sym_4519 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (h_step_2350 : ϱ ≤ h_step_25787) (m : ℕ)
    (aux_sym_8417 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := aux_lem_18254 (1 : aux_sym_2902 p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.aux_lem_2523 hL
  obtain ⟨g, g₀, g₁⟩ := eq_of_lin_indep_zmod_lem_9 (a := (aux_sym_253 0 + (m : ZMod (p ^ (j + 1))) • aux_sym_253 1 : aux_sym_7019 p j))
    (b := aux_sym_253 1) (by rw [aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118, finsupp_eq_lem_118]; exact lin_indep_zmod_lem_12 _)
  have f₀ : aux_sym_9634 (aux_sym_53 g 0) = fun ω => aux_sym_9634 (aux_sym_53 1 0) ω + m • aux_sym_9634 (aux_sym_53 1 1) ω := by
    funext ω
    simp only [aux_sym_9634, g₀, aux_lem_32335, aux_eq_lem_4425, aux_lem_32901, nsmul_eq_mul]
  have f₁ : aux_sym_9634 (aux_sym_53 g 1) = aux_sym_9634 (aux_sym_53 1 1) := by rw [g₁, aux_lem_32901]
  change q (aux_decl_574 σ fun ω => aux_sym_9634 (aux_sym_53 1 0) ω + m • aux_sym_9634 (aux_sym_53 1 1) ω) ⊞₂ q' (aux_decl_574 σ (aux_sym_9634 (aux_sym_53 1 1))) =
    q (aux_decl_574 σ (aux_sym_9634 (aux_sym_53 1 0))) ⊞₂ q' (aux_decl_574 σ (aux_sym_9634 (aux_sym_53 1 1)))
  rw [← hq.aux_sym_2841.eqv σ _ (u₀.aux_lem_5600 (m • ·)).aux_decl_90, ← hq'.aux_sym_2841.eqv σ _ u₀.snd,
    ← hq.aux_sym_2841.eqv σ _ u₀.aux_decl_90, ← aux_sym_5795, ← aux_sym_5795]
  congr 1
  have P := hq.aux_sym_3472 h hG hq' g
  have P₁ := hq.aux_sym_3472 h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : aux_sym_6687 W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => aux_sym_9634 (aux_sym_53 1 0) ω + m • aux_sym_9634 (aux_sym_53 1 1) ω) ⊞₂ h_step_25787 • x (aux_sym_9634 (aux_sym_53 1 1)) =
        ϱ • x (aux_sym_9634 (aux_sym_53 1 0)) ⊞₂ h_step_25787 • x (aux_sym_9634 (aux_sym_53 1 1)) := fun x e l =>
    Le.aux_lem_143 (e.smul ϱ) (e.smul h_step_25787) (l.aux_lem_75 h_step_2350) m u₀
  have theta : aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_25787 : ℝ)) =
      aux_sym_318 W aux_sym_5913 (1 : aux_sym_2902 p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_25787 : ℝ)) := by
    rw [finsupp_of_nnreal_lem_2, finsupp_of_nnreal_lem_2, f₀, f₁]
    exact sh _ aux_lem_13833 aux_lem_10197
  refine O.aux_eq_lem_3793 h hG (P.1.congr h hG theta).aux_sym_208 P₁.1.aux_sym_208 ?_
  have up := hG.zmod_lt_lem_8 h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, aux_lem_32901, aux_lem_32901, aux_eq_lem_8300, eq_of_zmod_lem_286, finsupp_eq_lem_118,
    finsupp_eq_lem_118, eq_of_zmod_lem_220, map_natCast, aux_sym_8417]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') (h_step_2350 : ϱ ≤ h_step_25787)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.aux_sym_4519 h hG hq' h_step_2350 1 (by simpa using O.Z.aux_lem_8200 hq.aux_sym_8338 hq'.aux_sym_8338 hγ) hL
theorem of_nnreal_lem_43 (O : AuxNs5555 D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.aux_lem_27726 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_step_2350 : ϱ ≤ h_step_25787) {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_step_25787 • G.up (j + 1) L' =
      q L ⊞₂ h_step_25787 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.aux_sym_4519 h hG (O.of_nnreal_lem_43 h hG h_step_25787) h_step_2350 p (by simp) hL
private theorem Lift.aux_sym_472 (hq : O.Lift ϱ γ q) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hb : aux_sym_1611 p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.zmod_lt_lem_8 h j.le_succ
  have aux_sym_9322 := eq_of_zmod_lem_220 (p := p) (j := j)
  have hd := (aux_sym_8872 _).1 hu
  rw [aux_sym_9322, map_sub, map_mul, map_mul, ← aux_sym_9322 b, hb, zero_mul, sub_zero, ← aux_sym_9322, ← aux_sym_9322] at hd
  obtain ⟨u, rfl⟩ := (aux_sym_8872 a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := aux_sym_9322 (↑u⁻¹ * b)
    rw [map_mul, ← aux_sym_9322 b, hb, mul_zero] at this
    simpa [aux_sym_1611] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (aux_sym_8872 _).2 (by
    rw [aux_sym_9322, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← aux_sym_9322]
    exact right_ne_zero_of_mul hd)
  have h_step_42058 := hE.aux_lem_5600 (m • ·)
  have hW : AuxNs2909 (aux_sym_352 (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    h_step_42058.swap.aux_sym_4519 fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.aux_sym_303 h hG u h_step_42058.aux_decl_90, aux_sym_7494 (q fun ω => E₁ ω + m • E₂ ω),
    Le.aux_lem_143 (up.1.eqv.smul ϱ) hq.aux_sym_2841.eqv
      ((O.of_nnreal_lem_43 h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, aux_sym_7494 (ϱ • G.up (j + 1) E₂)]
  exact hq.aux_sym_4519 h hG (O.of_nnreal_lem_43 h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.aux_lem_5479 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => aux_sym_1611 p 0 (g 0 0) = 0
      | (s : ZMod p) => aux_sym_1611 p 0 (g 0 1) = s * aux_sym_1611 p 0 (g 0 0)) :
    q (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (aux_sym_378 (g 1) ![E₁, E₂]) =
      aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [aux_eq_lem_3432, aux_eq_lem_3432]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.aux_sym_472 h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.aux_sym_472 h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.aux_lem_5600 (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [eq_of_zmod_lem_220, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← eq_of_zmod_lem_220,
      ← eq_of_zmod_lem_220]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.aux_sym_11003 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_25787 γ' q') {L L'} (hL : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs3858 (q L) ∧ AuxNs3858 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.aux_sym_9678; omega
  set h_step_7962 := ![aux_sym_7499 η l j ϱ γ, aux_sym_7499 η l j h_step_25787 γ']
  have hγ : ∀ α i, aux_sym_5666 p (h_step_7962 α i) :=
    Fin.forall_fin_two.2 ⟨aux_sym_10382 hq.aux_sym_8338, aux_sym_10382 hq'.aux_sym_8338⟩
  refine ⟨(aux_sym_7087.aux_sym_1611 hL.aux_decl_90 hp (hγ 0) (hq.aux_sym_3679 L hL.aux_decl_90)).2, ?_⟩
  have xs : ∀ α, aux_sym_7087 (aux_sym_6141 W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (nnreal_aux_3 D (j + 1) (h_step_7962 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.aux_sym_3679 L hL.aux_decl_90, hq'.aux_sym_3679 L' hL.snd⟩
  have fx : ∀ α, aux_sym_34 (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.aux_sym_2841.eqv.aux_sym_35 hL.aux_decl_90, hq'.aux_sym_2841.eqv.aux_sym_35 hL.snd⟩
  have one : ∀ α, aux_sym_378 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [aux_sym_378, Matrix.one_apply]
  have h_step_15265 : ∀ α i, aux_sym_623 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      aux_sym_1611 p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [aux_sym_623, aux_sym_378, Matrix.one_apply, apply_ite (aux_sym_1611 p 0), eq_of_zmod_lem_220]
  have aux_sym_3679 := aux_sym_7565 (D := D) hL.aux_sym_2781 1 isUnit_one h_step_7962 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [h_step_15265] at aux_sym_3679
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => aux_sym_1611 p a.2 ∘ ![L, L'] a.1)
    hL.of_zmod_lem_277
  have sub := D.aux_sym_11003 hp (E := fun a : Fin 2 × Fin (j + 1) => aux_sym_1611 p a.2 ∘ ![L, L'] a.1)
    hL.of_zmod_lem_277 (fun a => h_step_7962 a.1 a.2) fun a => hγ _ _
  rw [flat.finset_eq_lem_2 fun a => mem _ a (hγ _ _)] at sub
  rw [aux_eq_lem_11186 fun α _ => flat.finset_eq_lem_163 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    eq_of_finset_lem_130 (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at aux_sym_3679
  rw [AuxNs3858] at sub ⊢
  rwa [← aux_sym_3679.aux_decl_3.1, ← aux_sym_3679.aux_decl_3.2.1] at sub
end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
