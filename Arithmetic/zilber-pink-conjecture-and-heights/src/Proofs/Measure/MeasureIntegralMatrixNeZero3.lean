module

public import Proofs.Measure.MeasureMatrixZmodEq21

public import Proofs.ZMod.ZmodPrimeNnrealMem

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_22646)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (finset_eq_lem_70 eq_zero_of_zmod_lem_6 eq_of_zmod_lem_365 aux_lem_14401)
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

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

private theorem ne_zero_of_zmod_lem_5 (v : OnePoint (ZMod p)) : zmodDef_303 p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [zmodDef_303, e] using congrArg (fun f : auxDef_270 p => (f 0, f 1)) h

private theorem eq_of_zmod_lem_310 (v : OnePoint (ZMod p)) : aux_sym_4010 (aux_sym_198 p (.refl ℕ) (e p 0))
    (aux_sym_198 p (.refl ℕ) (e p 1)) v = aux_sym_198 p (.refl ℕ) (zmodDef_303 p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [aux_sym_4010, zmodDef_303, aux_lem_32335, aux_eq_lem_4425]

omit [W.IsDense] in
private theorem exists_of_zmod_lem (D : AuxNs413 W) {a b : aux_sym_1797 → ZMod p} (h : AuxNs2909 (aux_sym_352 a b)) :
    ∃ g : auxDef_4947, ∀ γ, aux_sym_5666 p γ → ∀ v, D.aux_sym_2265 γ (aux_sym_4010 a b v) =
      g • (D.B (.refl ℕ)).F γ (zmodDef_303 p (e p 0) (e p 1) v) := by
  have h0 := aux_sym_2444.aux_lem_10183 (ι := .refl ℕ) (aux_sym_2444.lin_indep_zmod_lem_2 (p := p))
  obtain ⟨g, ha, hb⟩ :=
    aux_sym_1069.aux_lem_2523 h0.1 h.1 (aux_sym_1069.aux_lem_22646 h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (ne_zero_of_zmod_lem_5 v),
    D.eqv γ hγ g _ (aux_sym_2444.aux_lem_22160 (ne_zero_of_zmod_lem_5 v)), ← eq_of_zmod_lem_310 v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem aux_lem_13906 (D : AuxNs413 W) {u : W.M.F} (hu : aux_sym_6945 u) :
    (D.B (.refl ℕ)).AuxNs3975 u := by
  refine (D.B _).aux_lem_3759 (fun d hd => ?_) fun φ hφ => ?_
  · have hf := aux_sym_2444.aux_lem_22160 (ι := .refl ℕ) hd
    rw [D.link _ 1 d aux_sym_2444.aux_lem_24873 hd, aux_sym_876, ((D.aux_sym_2841 aux_sym_2444.aux_lem_24873).aux_sym_3123 _ hf).aux_sym_6021
      (((D.eqv 1 aux_sym_2444.aux_lem_24873).aux_sym_35 hf).aux_sym_6757 hf.1) hu]
  · obtain ⟨n, hn⟩ := (aux_sym_2444.eventually_filter_lem hφ).exists
    rw [show (D.B _).H 1 φ = aux_sym_2444.finsetDef_401 W (.refl ℕ) (Finset.range n) φ from
      D.finsupp_fld _ φ n (aux_sym_2444.finset_finsupp_iff_lem.1 hn) hφ.1, aux_sym_876,
      (aux_sym_2444.of_finset_lem_177 _ φ).aux_sym_6021 ⟨_, aux_sym_2444.of_finset_lem_371 _ φ⟩ hu]

section AuxStruct209

variable (D : AuxNs413 W) {e e' : aux_sym_1797 → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : AuxNs2909 (aux_sym_352 e e')) (hγ : aux_sym_5666 p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem integral_lem_23 : aux_sym_2804 (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) ^ 2 =
    ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_of_zmod_lem D he
  simp only [hg γ hγ, ← eq_of_zmod_lem_330]
  rw [← aux_sym_2604, aux_sym_5245, aux_sym_2604, ← D.aux_sym_5494 (.refl ℕ)]
  exact (measure_integrable_eq_zero_of_finset_lem C).choose_spec.2.2 _ _ _ _ aux_sym_2444.lin_indep_zmod_lem_2 γ hγ s

theorem aux_lem_15419 (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aux_sym_312 p C (fun v => D.aux_sym_2265 (γ + γ') (aux_sym_4010 e e' v)) s =
      aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s ⊞₂
        aux_sym_312 p C (fun v => D.aux_sym_2265 γ' (aux_sym_4010 e e' v)) s := by
  obtain ⟨g, hg⟩ := exists_of_zmod_lem D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← eq_of_zmod_lem_330]
  rw [(D.B _).of_zmod_nnreal_lem_56 aux_sym_2444.lin_indep_zmod_lem_2 hγ hγ' h0, aux_sym_5795]

theorem aux_lem_21186 : AuxNs3846 (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := exists_of_zmod_lem D he
  simp only [hg γ hγ, ← eq_of_zmod_lem_330]
  refine AuxNs3846.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [eq_zero_of_zmod_lem_6, aux_eq_zero_lem_1076]
  have h := ((D.B _).of_zmod_finset_lem_4 aux_sym_2444.lin_indep_zmod_lem_2 hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [aux_lem_13906 D hu, (D.B _).aux_lem_11811.cone.zero]) s).2
  rw [eq_of_zmod_lem_365 hC (fun v _ aux_sym_6589 => ite_eq_right_iff.2 fun h => absurd h aux_sym_6589),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem of_zmod_lem_88 (v : OnePoint (ZMod p)) : aux_sym_34 (aux_sym_352 e e') (D.aux_sym_2265 γ (aux_sym_4010 e e' v)) :=
  ((D.eqv γ hγ).aux_sym_35 ((aux_lem_14401 he v).1.comp (aux_lem_30302 (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((aux_lem_14401 he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem aux_lem_32957 : aux_sym_34 (aux_sym_352 e e') (aux_sym_312 p C (fun v => D.aux_sym_2265 γ (aux_sym_4010 e e' v)) s) :=
  (aux_lem_10354 (aux_sym_352 e e')).fib C _ s fun v _ => of_zmod_lem_88 D he hγ v

theorem aux_eq_lem_14213 :
    D.aux_sym_2265 γ (aux_sym_4010 e e' s) ⊞₂ D.aux_sym_2265 γ (aux_sym_8286 e e' s) = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ e' := by
  obtain ⟨g, hg⟩ := exists_of_zmod_lem D he
  have aux_sym_6589 := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact aux_sym_7494 _ _
  | coe t =>
    have h₀ : D.aux_sym_2265 γ e = _ := (funext fun ω => by simp [aux_sym_4010] :
      aux_sym_4010 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ aux_sym_6589 ((0 : ZMod p) : OnePoint (ZMod p))
    rw [aux_sym_6589, show D.aux_sym_2265 γ (aux_sym_8286 e e' (t : OnePoint (ZMod p))) = _ from aux_sym_6589 OnePoint.infty, h₀,
      show D.aux_sym_2265 γ e' = _ from aux_sym_6589 OnePoint.infty, ← aux_sym_5795, ← aux_sym_5795]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![aux_sym_1256.e p 0, t • aux_sym_1256.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (aux_sym_2444.lin_indep_zmod_lem_2 (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [zmodDef_303]
    rw [← (D.B _).eq_of_zmod_lem_299 hγ ht (aux_sym_1256.e p 1), (D.B _).aux_sym_4246 hγ hind, zero_smul, add_zero]

end AuxStruct209

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem AuxNs2004.mem_of_zmod_nnreal_lem_5 {D : AuxNs413 W} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : AuxNs2004 D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) :
    aux_sym_1256.nnreal_aux_3 D n γ E₁ ∈ 𝒦 ∧ aux_sym_1256.nnreal_aux_3 D n γ E₂ ∈ 𝒦 :=
  ⟨h.nnreal_aux_3 hγ 0, h.nnreal_aux_3 hγ 1⟩

def matrixDef_208 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def zmodDef_204 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : aux_sym_1797 → ZMod (p ^ n) :=
  zmodDef_46 (matrixDef_208 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem of_zmod_lem_229 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (matrixDef_208 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [matrixDef_208]

omit [Fact p.Prime] in
theorem eq_of_zmod_lem_281 {R : Type} [CommRing R] (E₁ E₂ : aux_sym_1797 → R) (s : OnePoint (ZMod p)) :
    aux_sym_378 (matrixDef_208 R s 0) ![E₁, E₂] = aux_sym_4010 E₁ E₂ s ∧
      aux_sym_378 (matrixDef_208 R s 1) ![E₁, E₂] = aux_sym_8286 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [aux_sym_378, matrixDef_208, aux_sym_4010, aux_sym_8286]

variable (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem aux_eq_lem_1304 {i : ℕ} (hi : i < n + 1) :
    aux_sym_1611 p i ∘ zmodDef_204 E₁ E₂ s = aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) s := by
  rw [zmodDef_204, eq_of_zmod_lem_117 _ _ hi]
  funext ω
  cases s with
  | infty => simp [aux_sym_623, aux_sym_378, matrixDef_208, aux_sym_4010, zmod_eq_lem_209]
  | coe x =>
    simp [aux_sym_623, aux_sym_378, matrixDef_208, aux_sym_4010, zmod_eq_lem_209]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem aux_eq_lem_5933 (i : ℕ) :
    aux_sym_1611 p i ∘ aux_sym_8286 E₁ E₂ s = aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) s := by
  cases s <;> rfl

private theorem aux_eq_lem_1061 : zmodDef_46 (matrixDef_208 _ s 1) ![E₁, E₂] = aux_sym_8286 E₁ E₂ s := by
  funext ω
  refine (zmod_bijective_lem_5 (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (eq_of_zmod_lem_117 (matrixDef_208 _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [aux_sym_623, aux_sym_378, matrixDef_208, aux_sym_8286, zmod_eq_lem_209]

theorem aux_lem_18812 : AuxNs6494 ![E₁, E₂] ![zmodDef_204 E₁ E₂ s, aux_sym_8286 E₁ E₂ s] := by
  convert of_matrix_zmod_lem_7 ![E₁, E₂] (of_zmod_lem_229 _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (aux_eq_lem_1061 E₁ E₂ s).symm]

variable {E₁ E₂} {D : AuxNs413 W} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))

include hE

theorem aux_lem_13825 : AuxNs2909 (aux_sym_352 (zmodDef_204 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) :=
  aux_lem_21941.1 ((aux_lem_18812 E₁ E₂ s).aux_sym_4795 (aux_lem_21941.2 hE))

theorem aux_lem_1379 {i : ℕ} (hi : i < n + 1) : AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) :=
  (aux_sym_8692 (aux_lem_21941.2 hE)).comp (aux_lem_30302
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun aux_sym_797 => ⟨fun a => if a.1 = 0 then aux_sym_797.1 else aux_sym_797.2, by simp⟩)

theorem aux_lem_27523 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i))
    (hγ' : ∀ i, aux_sym_5666 p (γ' i)) {x y : W.M.F} (hx : aux_sym_34 (aux_sym_4010 E₁ E₂ s) x)
    (hy : aux_sym_34 (aux_sym_8286 E₁ E₂ s) y)
    (aux_sym_8270 : aux_sym_7087 (aux_sym_6141 W _ (aux_sym_4010 E₁ E₂ s)) x (nnreal_aux_3 D _ γ (aux_sym_4010 E₁ E₂ s)))
    (ny : aux_sym_7087 (aux_sym_6141 W _ (aux_sym_8286 E₁ E₂ s)) y (nnreal_aux_3 D _ γ' (aux_sym_8286 E₁ E₂ s))) :
    aux_sym_7087 (zmodFinsetDef_2 W _ ![E₁, E₂]) (x ⊞₂ y)
      (nnreal_aux_3 D _ γ (zmodDef_204 E₁ E₂ s) ⊞₂ nnreal_aux_3 D _ γ' (aux_sym_8286 E₁ E₂ s)) := by
  have hl := eq_of_zmod_lem_281 E₁ E₂ s
  simpa only [finset_eq_lem_70, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    aux_eq_lem_1061, zmodDef_204] using finset_of_matrix_zmod_lem_2 (D := D) (aux_lem_21941.2 hE)
      (of_zmod_lem_229 _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ aux_sym_8270, hl.2 ▸ ny⟩) hp

theorem of_nnreal_lem_185 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, aux_sym_5666 p (δ i)) :
    nnreal_aux_3 D _ δ (zmodDef_204 E₁ E₂ s) ⊞₂ nnreal_aux_3 D _ δ (aux_sym_8286 E₁ E₂ s) =
      nnreal_aux_3 D _ δ E₁ ⊞₂ nnreal_aux_3 D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := aux_exists_lem_532 D (aux_lem_21941.2 hE)
  obtain ⟨K₂, h₂⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_13825 s hE))
  have hb {F K} (h : AuxNs2004 D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.aux_sym_2265 (δ i) (aux_sym_1611 p i ∘ F a) ∈ K := h.aux_sym_2265 (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.aux_sym_8544 (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((aux_eq_lem_11186 fun i hi => ?_).trans (h₁.flat.aux_sym_8544 (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [aux_eq_lem_1304 E₁ E₂ s (Finset.mem_range.1 hi), aux_eq_lem_5933]
  exact aux_eq_lem_14213 D (aux_lem_1379 hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
