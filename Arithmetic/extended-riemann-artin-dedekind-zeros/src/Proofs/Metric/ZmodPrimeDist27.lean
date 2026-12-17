module

public import Proofs.Metric.ZmodPrimeDistLe16
import Proofs.Finset.NnrealFinsetCardEq5
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasureIntegralZmod12
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.ZmodPrimeNs10

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

def aux_sym_9805 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n)) (k : ℕ) (t : Θ)
    (e : Fin (r + 1) × ν → ZMod (p ^ n)) : Fin (r + 1) × ν → ZMod (p ^ n) :=
  fun x => if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * e x + φ x t e else e x

theorem aux_injective_lem_182 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (k : ℕ) (t : Θ) : Function.Injective (aux_sym_9805 (p := p) u φ k t) := by
  intro e e' h
  suffices H : ∀ m : ℕ, ∀ x : Fin (r + 1) × ν, (x.1 : ℕ) < m → e x = e' x by
    funext x
    exact H _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
    intro x hx
    have aux_sym_8976 : ∀ x', x'.1 < x.1 → e x' = e' x' := fun x' hx' =>
      ih x' (lt_of_lt_of_le (Fin.lt_def.1 hx') (Nat.lt_succ_iff.1 hx))
    have hx' := congrFun h x
    simp only [aux_sym_9805] at hx'
    split_ifs at hx' with hk
    · rw [hφ x t e e' aux_sym_8976] at hx'
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx')
    · exact hx'

theorem le_of_zmod_nnreal_lem_35 (S : aux_sym_10109 D) {n r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, aux_sym_9833.AuxNs5949 n (A x))
    {G : aux_sym_1797 → Fin (r + 1) × ν → ZMod (p ^ n)} (hG : AuxNs2909 G) (l : Fin (r + 1)) :
    aux_sym_9833.Cone.aux_decl_413 S n A G =
      aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x) (fun ω x => G ω x) ⊞₂
        aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) (fun ω x => G ω x) := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun x ω => G ω x) hG
  have hu : ∀ x, aux_sym_9833.zmodPrimeNnrealDef_6 S n (A x) (fun ω => G ω x) ∈ ℒ :=
    fun x => hmem x _ (aux_sym_9833.Cone.aux_sym_6999 S (hA x))
  have huniv : (Finset.univ : Finset (Fin (r + 1) × ν)) =
      Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l) ∪
        Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
      Function.Embedding.coe_subtype]
    rcases lt_or_ge x.1 l with h | h
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l))
      (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd a.2 (not_lt.2 (hb ▸ b.2))
  simp only [aux_sym_9833.Cone.aux_decl_413]
  rw [huniv, h_step_50765.eq_of_finset_lem_148 hd (fun i _ => hu i), h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _),
    h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _)]
  rfl

theorem dist_le_of_zmod_nnreal_lem_6 (S : aux_sym_10109 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, aux_sym_9833.AuxNs5949 n (A x)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ x, ∀ μ ∈ aux_decl_165 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → aux_sym_788) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, aux_sym_1797 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, aux_sym_1797 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (aux_sym_9505 W (G l)) (aux_sym_9505 W (G' l)) ≤ η₁ l)
    {T : aux_sym_1797 → Θ} {E : aux_sym_1797 → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, auxDef_10189 T (G' l))
    (aux_sym_8976 : ∀ l, auxDef_10189 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, AuxNs2909 (aux_sym_352 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_step_17361 : ∀ l, ∃ y₀ : W.M.F, (B l).aux_sym_7508 y₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (h_step_21099 : ∀ l, ∃ z₀ : W.M.F, (B l).aux_sym_10349 W z₀ ∧
      dist (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l)
    (l : Fin (r + 1)) :
    dist (aux_sym_314 W (B l) ϱ (aux_sym_9833.Cone.aux_decl_413 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x))
      (aux_sym_9833.Cone.aux_decl_413 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) ≤
      2 * ϱ * η₁ l + 4 * η₂ l := by
  classical
  obtain ⟨h_step_4308, -, hI0⟩ := aux_sym_3104.1 (hU 0)
  let e0 : ({x : Fin (r + 1) × ν // (0 : Fin (r + 1)) ≤ x.1} → ZMod (p ^ n)) ≃
      (Fin (r + 1) × ν → ZMod (p ^ n)) :=
    { toFun := fun g x => g ⟨x, Fin.zero_le _⟩, invFun := fun f x => f x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hE : AuxNs2909 E := h_step_4308.comp (aux_lem_18682 e0)
  have hI : Indep E (G' 0) :=
    hI0.mono (fun ω ω' h => funext fun x => congrFun h ⟨x, Fin.zero_le _⟩) (fun _ _ h => h)
  have hV : ∀ k : ℕ, AuxNs2909 fun ω => aux_sym_9805 u φ k (T ω) (E ω) := by
    intro k
    let aux_sym_2110 : Γ' 0 → (Fin (r + 1) × ν → ZMod (p ^ n)) ≃ (Fin (r + 1) × ν → ZMod (p ^ n)) := fun γ =>
      if h : ∃ ω, G' 0 ω = γ then
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (aux_injective_lem_182 u φ hφ k (T h.choose)))
      else Equiv.refl _
    have key := (Indep.aux_sym_4519 hE hI aux_sym_2110).1
    convert key using 1
    funext ω
    have h : ∃ ω', G' 0 ω' = G' 0 ω := ⟨ω, rfl⟩
    dsimp only [aux_sym_2110]
    rw [dif_pos h, Equiv.ofBijective_apply, hT 0 _ _ h.choose_spec]
  have h_step_47652 : AuxNs2909 fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    let res : (Fin (r + 1) × ν → ZMod (p ^ n)) →+ ({x : Fin (r + 1) × ν // x.1 < l} → ZMod (p ^ n)) :=
      { toFun := fun g x => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hs : Function.Surjective res := fun g =>
      ⟨fun x => if h : x.1 < l then g ⟨x, h⟩ else 0, funext fun x => by simp [res, x.2]⟩
    have := (hV l).comp (aux_lem_30302 res hs)
    convert this using 1
    funext ω x
    simp [res, aux_sym_9805, Fin.lt_def.1 x.2]
  have hfix : aux_sym_34 (G' l) (aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
      fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) := by
    refine aux_sym_34.mono (aux_sym_9833.Cone.aux_lem_11205 S (fun x => hA x) h_step_47652) ?_
    intro ω ω' h
    have hT' := hT l ω ω' h
    have hL := aux_sym_8976 l ω ω' h
    funext x
    have hx : E ω x = E ω' x := congrFun hL x
    show (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) = (u x : ZMod (p ^ n)) * E ω' x + φ x (T ω') (E ω')
    rw [hx, hT', hφ (x : Fin (r + 1) × ν) (T ω') (E ω) (E ω')
      (fun x' hx' => congrFun hL ⟨x', lt_trans hx' x.2⟩)]
  let f : Fin (r + 1) × ν → Γ' l → ZMod (p ^ n) := fun x γ =>
    if h : ∃ ω, G' l ω = γ then φ x (T h.choose) (E h.choose) else 0
  have hf : ∀ ω (x : Fin (r + 1) × ν), x.1 = l → f x (G' l ω) = φ x (T ω) (E ω) := by
    intro ω x hxl
    have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos h, hT l _ _ h.choose_spec]
    have hL := aux_sym_8976 l _ _ h.choose_spec
    exact hφ x (T ω) _ _ (fun x' hx' => congrFun hL ⟨x', hxl ▸ hx'⟩)
  let u' : {x : Fin (r + 1) × ν // l ≤ x.1} → (ZMod (p ^ n))ˣ := fun x => if x.1.1 = l then u x else 1
  let φ' : {x : Fin (r + 1) × ν // l ≤ x.1} → Γ' l → ZMod (p ^ n) := fun x γ =>
    if x.1.1 = l then f x γ else 0
  have aux_sym_4939 : AuxNs2909 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  have h_step_41509 : AuxNs2909 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  rw [le_of_zmod_nnreal_lem_35 S hA aux_sym_4939 l, le_of_zmod_nnreal_lem_35 S hA h_step_41509 l]
  have h_step_11548 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by
      have := Fin.lt_def.1 x.2
      omega
    rw [if_pos hx]
  have h_step_54627 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    rw [if_pos (Fin.lt_def.1 x.2)]
  have h_step_42983 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => (u' x : ZMod (p ^ n)) * E ω x + φ' x (G' l ω) := by
    funext ω x
    by_cases hxl : (x : Fin (r + 1) × ν).1 = l
    · have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by rw [hxl]; omega
      rw [if_pos hx]
      dsimp only [u', φ']
      rw [if_pos hxl, if_pos hxl, hf ω x hxl]
    · have h2 : ((x : Fin (r + 1) × ν).1 : ℕ) ≠ l := fun h => hxl (Fin.ext h)
      have h3 := Fin.le_def.1 x.2
      have hx : ¬ ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by omega
      rw [if_neg hx]
      dsimp only [u', φ']
      rw [if_neg hxl, if_neg hxl, Units.val_one, one_mul, add_zero]
  have h_step_44805 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x := by
    funext ω x
    rw [if_neg (not_lt.2 (Fin.le_def.1 x.2))]
  rw [h_step_11548, h_step_54627, h_step_42983, h_step_44805]
  have key := zmod_dist_le_of_nnreal_lem_13 S (σ := {x : Fin (r + 1) × ν // l ≤ x.1}) (A := fun x => A x)
    (fun x => hA x) (fun x => h_step_2350 x) (hG l) (h₁ l) (F := fun ω x => E ω x) (hU l) (η₃ := 0)
    ⟨_, hfix, by rw [dist_self]⟩ (h_step_17361 l) (h_step_21099 l) u' φ'
  refine le_of_le_of_eq key ?_
  ring

end aux_sym_10207.AuxNs214.ZmodPrimeNs10

end
