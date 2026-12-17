module

public import Proofs.Measure.MeasureMatrixZmodEq
public import Proofs.ZMod.ZmodPrimeNnrealEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

section AuxStruct209
variable (D : AuxNs413 W) {e e' : aux_sym_1797 → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem aux_lem_22160 (ι : ℕ ↪ ℕ) {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs2909 (aux_sym_198 p ι d) :=
  (aux_iff_lem_1763.1 (of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem aux_lem_5969 (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : aux_sym_6945 u) : (D.B ι).AuxNs3975 u := by
  refine (D.B ι).aux_lem_3759 (fun d hd => ?_) fun φ hφ => ?_
  · have aux_sym_4795 := aux_lem_22160 ι hd
    rw [D.link ι 1 d (aux_sym_5666.const 1) hd, D.one _ aux_sym_4795, aux_sym_876,
      (aux_lem_13361 aux_sym_4795.1).aux_sym_6021 ((aux_sym_9660 aux_sym_4795.1).aux_sym_6757 aux_sym_4795.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (zmodDef_244 ι i φ) (finsetDef_233 p ι i : Set aux_sym_247) := fun _ _ e =>
      funext fun d => of_zmod_finset_lem_26 ι d.2.1 e
    let B := aux_sym_788.aux_decl_51 (finsetDef_233 p ι i)
    have on : B.aux_sym_7508 (aux_sym_9505 W (zmodDef_244 ι i φ)) := (aux_sym_9660 ⟨_, dep⟩).on (iff_of_finset_lem_54.1 dep)
    have neg : B.aux_sym_191 W = finsetDef_215 W (finsetDef_233 p ι i) := one_smul _ _
    have aux_sym_3123 := (of_nnreal_lem_262 B.aux_sym_2786 ⟨B.aux_sym_3123.1, B.aux_lem_7423.1.aux_sym_6757⟩ ⟨B.aux_sym_3123.2, B.aux_lem_7423.2.aux_sym_6757⟩ (aux_lem_13361 ⟨_, dep⟩)
      (aux_sym_788.aux_lem_21342 on) 1).2
    rw [one_smul] at aux_sym_3123
    rw [D.finsupp_fld ι φ i hi hφ.1, ← neg, aux_sym_876, aux_sym_3123.aux_sym_6021 ((aux_sym_6925 B).1.box _ on _ B.aux_lem_7423.2).aux_sym_6757 hu]

omit [W.IsDense] in
private theorem lin_indep_zmod_lem_10 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : auxDef_270 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem aux_lem_4759 (he : AuxNs2909 (aux_sym_352 e e')) : ∃ (g : auxDef_4947) (B : AuxNs857 p W.M), B.m = D.m ∧
    (∀ u, aux_sym_6945 u → B.AuxNs3975 u) ∧ ∀ γ, aux_sym_5666 p γ → ∀ C s, aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s =
      g • aux_sym_312 p C (fun v => B.F γ (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : AuxNs2909 (aux_sym_352 (aux_sym_271 p 0) (aux_sym_271 p 1)) := aux_lem_21941.1 (by
    convert aux_lem_25377 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : aux_decl_574 g (aux_sym_271 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : aux_decl_574 g (aux_sym_271 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.aux_sym_5494 ι, fun u => aux_lem_5969 D ι, fun γ hγ C s => ?_⟩
  rw [eq_of_zmod_lem_330]
  refine aux_eq_lem_16612 (fun v _ => ?_) s
  have line : aux_sym_198 p ι (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = aux_sym_4010 (aux_sym_271 p 0) (aux_sym_271 p 1) v := by
    cases v with
    | infty => exact finsupp_eq_lem_8 ι 1
    | coe s => simp only [zmodDef_303, aux_sym_4010, aux_lem_32335, aux_eq_lem_4425, finsupp_eq_lem_8, ZMod.natCast_zmod_val]; rfl
  have ne : zmodDef_303 p (Finsupp.single 0 1 : auxDef_270 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [zmodDef_303]
    | coe s => exact fun h => by simpa [zmodDef_303] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (aux_sym_3104.1 (aux_lem_14401 hc v).1).1]
  cases v <;> rfl

variable (he : AuxNs2909 (aux_sym_352 e e')) (hγ : aux_sym_5666 p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem integral_lem_23 : aux_sym_2804 (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) ^ 2 =
    ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := aux_lem_4759 D he
  rw [h γ hγ, ← aux_sym_2604, aux_sym_5245, aux_sym_2604, (measure_integrable_eq_zero_of_finset_lem C).choose_spec.2.2 _ B _ _ lin_indep_zmod_lem_10 γ hγ, hm]
theorem aux_lem_15419 (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aux_sym_312 p C (fun v => D.aux_sym_2265 (γ + γ') (aux_sym_4010 e e' v)) s =
      aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s ⊞₂ aux_sym_312 p C (fun v => D.aux_sym_2265 γ' (aux_sym_4010 e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := aux_lem_4759 D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.of_zmod_nnreal_lem_56 lin_indep_zmod_lem_10 hγ hγ' h0, aux_sym_5795]
theorem aux_lem_21186 : AuxNs3846 (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) := by
  classical
  obtain ⟨g, B, -, aux_sym_4773, h⟩ := aux_lem_4759 D he
  rw [h γ hγ]
  refine AuxNs3846.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [eq_zero_of_zmod_lem_6, aux_eq_zero_lem_1076]
  have := (B.of_zmod_finset_lem_4 lin_indep_zmod_lem_10 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [aux_sym_4773 u hu, B.aux_lem_11811.cone.zero]) s).2
  rw [eq_of_zmod_lem_365 ha fun v _ aux_sym_6589 => ite_eq_right aux_sym_6589, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem of_zmod_lem_88 (v : OnePoint (ZMod p)) : aux_sym_34 (aux_sym_352 e e') (D.aux_sym_2265 γ (aux_sym_4010 e e' v)) :=
  ((D.eqv γ hγ).aux_sym_35 (aux_sym_3104.1 (aux_lem_14401 he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((aux_lem_14401 he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem aux_lem_32957 : aux_sym_34 (aux_sym_352 e e') (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) :=
  (aux_lem_10354 _).fib C _ s fun v _ => of_zmod_lem_88 D he hγ v
theorem aux_eq_lem_14213 : D.aux_sym_2265 γ (aux_sym_4010 e e' s) ⊞₂ D.aux_sym_2265 γ (aux_sym_8286 e e' s) = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ e' := by
  cases s with
  | infty => exact aux_sym_7494 _ _
  | coe s =>
    simpa only [aux_sym_4010, aux_sym_8286, nsmul_eq_mul] using
      Le.aux_lem_143 (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end AuxStruct209

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem AuxNs2004.mem_of_zmod_nnreal_lem_5 {D : AuxNs413 W} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : AuxNs2004 D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) : aux_sym_1256.nnreal_aux_3 D n γ E₁ ∈ 𝒦 ∧ aux_sym_1256.nnreal_aux_3 D n γ E₂ ∈ 𝒦 :=
  ⟨h.nnreal_aux_3 hγ 0, h.nnreal_aux_3 hγ 1⟩
def matrixDef_208 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def zmodDef_204 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : aux_sym_1797 → ZMod (p ^ n) :=
  zmodDef_46 (matrixDef_208 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem of_zmod_lem_229 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (matrixDef_208 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [matrixDef_208]
omit [Fact p.Prime] in
theorem eq_of_zmod_lem_281 {R : Type} [CommRing R] (E₁ E₂ : aux_sym_1797 → R) (s : OnePoint (ZMod p)) :
    aux_sym_378 (matrixDef_208 R s 0) ![E₁, E₂] = aux_sym_4010 E₁ E₂ s ∧ aux_sym_378 (matrixDef_208 R s 1) ![E₁, E₂] = aux_sym_8286 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [aux_sym_378, matrixDef_208, aux_sym_4010, aux_sym_8286]

variable (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem aux_eq_lem_5717 (i : ℕ) (α : Fin 2) :
    aux_sym_623 i (matrixDef_208 _ s α) ![E₁, E₂] = aux_sym_378 (matrixDef_208 _ s α) ![aux_sym_1611 p i ∘ E₁, aux_sym_1611 p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, aux_sym_623, aux_sym_378, matrixDef_208, zmod_eq_lem_209]
theorem aux_eq_lem_1304 {i : ℕ} (hi : i < n + 1) :
    aux_sym_1611 p i ∘ zmodDef_204 E₁ E₂ s = aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) s := by
  rw [zmodDef_204, eq_of_zmod_lem_117 _ _ hi, aux_eq_lem_5717, (eq_of_zmod_lem_281 _ _ s).1]
omit [Fact p.Prime] in
theorem aux_eq_lem_5933 (i : ℕ) : aux_sym_1611 p i ∘ aux_sym_8286 E₁ E₂ s = aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) s := by
  cases s <;> rfl
private theorem aux_eq_lem_14823 :
    (fun α => zmodDef_46 (matrixDef_208 _ s α) ![E₁, E₂]) = ![zmodDef_204 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (zmod_bijective_lem_5 _).1 (funext fun i => ?_)⟩)
  have := eq_of_zmod_lem_117 (matrixDef_208 _ s 1) ![E₁, E₂] i.2
  rw [aux_eq_lem_5717, (eq_of_zmod_lem_281 _ _ s).2, ← aux_eq_lem_5933] at this
  exact congrFun this ω
theorem aux_lem_18812 : AuxNs6494 ![E₁, E₂] ![zmodDef_204 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] :=
  aux_eq_lem_14823 E₁ E₂ s ▸ of_matrix_zmod_lem_7 _ (of_zmod_lem_229 _ s)

variable {E₁ E₂} {D : AuxNs413 W} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
include hE
theorem aux_lem_13825 : AuxNs2909 (aux_sym_352 (zmodDef_204 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) :=
  aux_lem_21941.1 ((aux_lem_18812 E₁ E₂ s).aux_sym_4795 (aux_lem_21941.2 hE))
theorem aux_lem_1379 {i : ℕ} (hi : i < n + 1) : AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  exact aux_sym_3104.2 ⟨h₁.comp (zmod_lem_154 hi), h₂.comp (zmod_lem_154 hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem aux_lem_27523 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
    {x y : W.M.F} (hx : aux_sym_34 (aux_sym_4010 E₁ E₂ s) x) (hy : aux_sym_34 (aux_sym_8286 E₁ E₂ s) y)
    (aux_sym_8270 : aux_sym_7087 (aux_sym_6141 W _ (aux_sym_4010 E₁ E₂ s)) x (nnreal_aux_3 D _ γ (aux_sym_4010 E₁ E₂ s)))
    (ny : aux_sym_7087 (aux_sym_6141 W _ (aux_sym_8286 E₁ E₂ s)) y (nnreal_aux_3 D _ γ' (aux_sym_8286 E₁ E₂ s))) :
    aux_sym_7087 (zmodFinsetDef_2 W _ ![E₁, E₂]) (x ⊞₂ y) (nnreal_aux_3 D _ γ (zmodDef_204 E₁ E₂ s) ⊞₂ nnreal_aux_3 D _ γ' (aux_sym_8286 E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := eq_of_zmod_lem_281 E₁ E₂ s
  have := finset_of_matrix_zmod_lem_2 (D := D) (aux_lem_21941.2 hE) (of_zmod_lem_229 _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ aux_sym_8270, l₁ ▸ ny⟩) hp
  rwa [finset_eq_lem_70, finset_eq_lem_70, congrFun (aux_eq_lem_14823 E₁ E₂ s) 1] at this
theorem of_nnreal_lem_185 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, aux_sym_5666 p (δ i)) :
    nnreal_aux_3 D _ δ (zmodDef_204 E₁ E₂ s) ⊞₂ nnreal_aux_3 D _ δ (aux_sym_8286 E₁ E₂ s) = nnreal_aux_3 D _ δ E₁ ⊞₂ nnreal_aux_3 D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : aux_sym_1797 → ZMod (p ^ (n + 1))}, AuxNs2909 (aux_sym_352 L₁ L₂) → nnreal_aux_3 D _ δ L₁ ⊞₂ nnreal_aux_3 D _ δ L₂ =
      aux_sym_4518 (Finset.range (n + 1)) fun i => D.aux_sym_2265 (δ i) (aux_sym_1611 p i ∘ L₁) ⊞₂ D.aux_sym_2265 (δ i) (aux_sym_1611 p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D (aux_lem_21941.2 hL)
    exact (h.flat.aux_sym_8544 (fun i hi => h.aux_sym_2265 (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.aux_sym_2265 (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (aux_lem_13825 s hE)]
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [aux_eq_lem_1304 _ _ _ (Finset.mem_range.1 hi), aux_eq_lem_5933,
    aux_eq_lem_14213 D (aux_lem_1379 hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end aux_sym_4249.aux_sym_1256
