module

public import Proofs.Measure.MeasurePolyZmodDefs
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq2
public import Proofs.Measure.MeasureEnnrealNnreal

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_10033 AuxStruct26 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_9936 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    aux_sym_6360 (S ⊓ T) = aux_sym_6360 S * aux_sym_6360 T := by
  have inj : ∀ x, aux_sym_47 M.W (aux_sym_10991 K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((aux_eq_lem_8387 _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← eq_of_matrix_lem_379 _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.aux_iff_lem_1537.trans (Iff.trans ⟨?_, fun hx => ?_⟩ aux_iff_lem_1798.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem aux_lem_7496 (U : M.Sub Unit) : AuxNs2652 (aux_sym_6440.aux_sym_294 U : M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num), aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h₀, h₁]

theorem aux_ne_zero_lem_609 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    aux_sym_47 M.W (aux_sym_8762 (aux_sym_283 v) 2) (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [aux_sym_2966, of_matrix_lem_360]
  cases v <;> simp [aux_sym_9294, aux_sym_8762, aux_sym_439, aux_sym_283]

theorem aux_le_lem_7502 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (aux_sym_8762 (aux_sym_283 v) 2) ≤ U) :
    X ≤ (aux_sym_3244 fun j : Fin 2 => (aux_sym_6440.aux_sym_294 U).step ((1 : ℕ) - j)).map (matrixDef_277 (aux_sym_439 v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := aux_ne_zero_lem_609 (M := M) v
  have unit := (det_ne_zero_of_matrix_lem_22 (g := aux_sym_439 v) (by simp [det_eq_lem_43]) 2).isUnit
  have e : aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2) (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2)⁻¹ x) = x := by
    rw [aux_sym_2966, Matrix.mul_nonsing_inv _ unit, aux_sym_324]
  refine ⟨_, (aux_iff_lem_857 _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [aux_sym_6440.aux_eq_lem_8024, Pi.smul_def, hc] using this
  · simp [aux_sym_6440.aux_eq_lem_13615]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem card_le_of_finset_lem_30 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (aux_sym_8762 (aux_sym_283 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (aux_sym_8762 (aux_sym_283 s) 2) ≤ (aux_sym_10283 p N (fun v => aux_sym_6440.aux_sym_294 (Λ v)) s).step (N.card - 1) := by
  set D := detFinsetCardDef N (fun v => aux_sym_6440.aux_sym_294 (Λ v)) 1
  have idx : D.aux_sym_204 (N.card - 1) = 2 := by
    have : D.aux_sym_5734 = N.card := by simp [D, AuxStruct29.aux_sym_5734, detFinsetCardDef]
    rw [AuxStruct29.aux_sym_204, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [aux_eq_lem_4451 p N _ s fun v _ => aux_lem_7496 (Λ v), aux_sym_7634, AuxStruct29.aux_eq_lem_9634, idx, D.aux_eq_lem_8791 2 (aux_ne_zero_lem_515 s)]
  refine Sub.aux_lem_91 _ (le_trans (le_iInf fun v => ?_) (D.aux_le_lem_2179 le_rfl))
  simpa only [D, detFinsetCardDef, (aux_lem_7496 _).aux_decl_664] using aux_le_lem_7502 (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def auxDef_10394 (M : aux_sym_3844.{0} K) : (aux_sym_3472 M).Sub (Fin 2) :=
  (flat (M := M.toAuxStruct26)).symm (Sub.aux_sym_139 (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def aux_sym_215 (M : aux_sym_3844.{0} K) (s : OnePoint K) : (aux_sym_3472 M).Sub Unit := (auxDef_10394 M).map (aux_sym_8762 (aux_sym_283 s) 2)

def aux_sym_317 (s : OnePoint K) : Fin 2 → K := ![(aux_sym_283 s).2, (aux_sym_283 s).1]

theorem aux_iff_lem_1785 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (aux_sym_215 M s).1 ↔ ∃ w : M.W, x = fun _ k => aux_sym_317 s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      aux_sym_47 (Fin 2 → M.W) (aux_sym_8762 (aux_sym_283 s) 2) y = fun _ k => aux_sym_317 s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [aux_sym_9294, aux_sym_8762, aux_sym_317]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.aux_iff_lem_2056.1 (aux_iff_lem_1215.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, aux_iff_lem_1215.2 (Sub.aux_iff_lem_2056.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem aux_ne_zero_lem_199 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_317 s 0 * aux_sym_317 s' 1 - aux_sym_317 s 1 * aux_sym_317 s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [aux_sym_317, aux_sym_283, sub_eq_zero, eq_comm]

theorem aux_eq_lem_1987 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_215 M s ⊓ aux_sym_215 M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := aux_iff_lem_1785.1 hx.1
  obtain ⟨w', e⟩ := aux_iff_lem_1785.1 hx.2
  have : (aux_sym_317 s 0 * aux_sym_317 s' 1 - aux_sym_317 s 1 * aux_sym_317 s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (aux_sym_317 s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (aux_ne_zero_lem_199 h)).1 this
  exact Sub.aux_sym_334.2 (funext fun _ => funext fun _ => smul_zero _)

theorem aux_eq_lem_5102 (hM : M.aux_sym_127 = 1) (s : OnePoint K) : aux_sym_6360 (aux_sym_215 M s) = 1 / 2 := by
  have e : flat (M := M.toAuxStruct26) (κ := Fin 2) (aux_sym_215 M s) = Sub.aux_sym_139 (fun q => aux_sym_317 s q.2) ⊤ := Sub.ext fun x => by
    refine aux_iff_lem_1693.trans (aux_iff_lem_1785.trans (Iff.trans ?_ Sub.aux_iff_lem_2056.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (aux_eq_lem_15208 (aux_sym_215 M s)).trans ?_
  rw [e, Sub.aux_sym_139, eq_of_matrix_lem_379, ← aux_sym_3844.aux_sym_127, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, aux_sym_317 s k ≠ 0 := by cases s <;> simp [aux_sym_317, aux_sym_283]
  exact funext fun _ => by simpa [aux_sym_9294, hk] using congrFun hx ((), k)

theorem aux_eq_lem_10617 (hM : M.aux_sym_127 = 1) : (aux_sym_3472 M).aux_sym_127 = 1 := by
  rw [aux_sym_3844.aux_sym_127, ← (auxDef_14113 M).aux_eq_lem_15408, aux_eq_lem_1251, ← aux_sym_3844.aux_sym_127, hM]

theorem aux_lem_6437 (f : Module.End K M.W) (s : OnePoint K) : (aux_sym_215 M s).AuxNs99 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := aux_iff_lem_1785.1 hx
  exact aux_iff_lem_1785.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end aux_sym_4249.aux_sym_1256.AuxNs5076
