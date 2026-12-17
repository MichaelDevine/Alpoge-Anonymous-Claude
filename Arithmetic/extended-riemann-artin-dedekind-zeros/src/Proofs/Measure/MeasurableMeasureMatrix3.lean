module

public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixSubmoduleEq3
public import Proofs.Measure.MeasureMatrixPrime8
public import Proofs.Measure.MeasureMatrixSubmoduleEq7
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349.AuxNs3225
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

namespace MeasurableMeasureNs92

section AuxNs5479

variable {p : ℕ} [Fact p.Prime]

private theorem of_finset_lem_245 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : AuxNs5727 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.AuxNs5301 (u α)) : N.AuxNs5301 (aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.AuxNs5301 (u α)) → N.AuxNs5301 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.aux_sym_2786.aux_sym_5039 N.aux_sym_2786.aux_sym_5519 0
    | cons a l ih =>
      intro hl
      exact N.aux_sym_2786.aux_lem_29127 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem eq_of_finset_lem_411 {Ω M : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    aux_sym_3844.aux_decl_926 φ (hφ Unit) (aux_sym_4518 s u) = aux_sym_4518 s fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [aux_sym_3844.aux_eq_zero_lem_1355]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_3844.aux_sym_1736, ih]

private theorem sum_eq_of_zmod_finset_lem_2 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : aux_sym_1797) :
    aux_sym_1256.aux_sym_198 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * aux_sym_1256.aux_sym_198 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_1256.aux_sym_198]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425]
    simp only [ih]

private def zmodSumDef_2 (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : aux_sym_7019 p m :=
  ∑ l : Fin (r + 1), matrixDef_314 r s α l • (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)

private theorem eq_of_zmod_lem_223 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    zmodSumDef_2 p r m s α (α : ℕ) = 1 := by
  unfold zmodSumDef_2
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_314, aux_sym_253]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [aux_sym_253, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem of_zmod_lem_54 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    auxDef_11798 (zmodSumDef_2 p r m s α) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodDef_53, Finsupp.mapRange_apply, eq_of_zmod_lem_223, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [aux_sym_1611] at h1

private theorem zmod_lem_26 (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => aux_sym_8814 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω) α) =
      aux_sym_4243 ι (zmodSumDef_2 p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [aux_sym_4243, zmodSumDef_2, sum_eq_of_zmod_finset_lem_2, aux_sym_8814, Matrix.mulVec, dotProduct]

private theorem eq_of_nnreal_lem_506 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U α j - aux_sym_10075 c U α (j + 1)) = (c α j - c α (j + 1)) • aux_sym_9676 U := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, aux_sym_10075, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [aux_sym_4249.AuxNs4096.aux_sym_9676, hμ]

private def finsuppSumDef_3 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem aux_eq_lem_4628 (r : ℕ) (l : Fin (r + 1)) : finsuppSumDef_3 r (l : ℕ) = r := by
  unfold finsuppSumDef_3
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem mem_of_zmod_lem_18 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    zmodSumDef_2 p r m s α ∈ finsuppDef_46 p m (finsuppSumDef_3 r) (r : ℤ) := by
  unfold zmodSumDef_2 finsuppDef_46
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (aux_eq_lem_4628 r l)

private theorem of_zmod_lem_223 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    AuxNs5223 (finsuppSumDef_3 r) (aux_decl_292 (zmodSumDef_2 p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => aux_decl_292 (zmodSumDef_2 p r m s α) i ⊓ finsuppDef_46 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (mem_of_zmod_lem_18 r m s α)))

theorem aux_eq_lem_9915 {R : Type*} [CommRing R] (r : ℕ) : matrixDef_314 r (0 : R) = 1 := by
  ext i l
  simp only [matrixDef_314, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have aux_sym_8036 : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem of_zmod_lem_28 {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ} (a : aux_decl_584 r)
    (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) : zmodDef_34 S n a Z 0 = aux_sym_9833.Cone.aux_decl_413 S n a Z := by
  simp only [zmodDef_34, aux_sym_8814, Int.cast_zero, aux_eq_lem_9915, Matrix.one_mulVec]

theorem eq_of_zmod_nnreal_lem_90 {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) :
    zmodDef_173 S n (aux_sym_10075 y U) Z = zmodDef_34 S n (aux_sym_10075 (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [of_zmod_lem_28]
  rfl

end AuxNs5479

theorem nnreal_lt_lem_5 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) =
      aux_sym_10075 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [aux_sym_10075, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem nnreal_lt_lem_9 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    nnrealDef_51 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem of_nnreal_lem_317 {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c) (hd : nnrealDef_51 n d) :
    nnrealDef_51 n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem eq_of_nnreal_lem_51 {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : aux_sym_10075 (c + d) U = aux_sym_10075 c U + aux_sym_10075 d U := by
  funext i j
  simp [aux_sym_10075, add_smul]

theorem nnreal_lt_lem_7 {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    aux_sym_10075 (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (aux_sym_10075 y U + aux_sym_10075 (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      aux_sym_10075 y U + aux_sym_10075 (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [aux_sym_10075, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end MeasurableMeasureNs92

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

namespace MeasurableMeasureNs92

theorem aux_lem_19081 : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω) := by
  have h := aux_lem_18355 (p := p) (m := m) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  simpa [aux_sym_2772, aux_sym_1256.aux_sym_53] using h

theorem finsupp_sum_eq_of_nnreal_lem (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).AuxNs5301 y ∧
      aux_sym_2222 hφ y = zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) v := by
  classical
  have hγ : aux_sym_8188 p (aux_sym_9676 U) := of_measurable_lem_2 hU.measurableSet hUI
  refine ⟨aux_sym_4518 Finset.univ fun α : Fin (r + 1) => aux_sym_4518 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (aux_decl_292 (zmodSumDef_2 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact of_finset_lem_245 _ _ _ fun α _ => of_finset_lem_245 _ _ _ fun j _ =>
      (X.aux_decl_439 _).aux_sym_2786.aux_sym_5039 (X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) (of_zmod_lem_223 r m _ α (j + 1))) _
  · show aux_sym_3844.aux_decl_926 φ (hφ Unit) _ = _
    rw [eq_of_finset_lem_411]
    unfold zmodDef_34 aux_sym_9833.Cone.aux_decl_413
    congr 1
    funext α
    rw [eq_of_finset_lem_411]
    unfold aux_sym_9833.zmodPrimeNnrealDef_6 aux_sym_4518
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (aux_decl_292 (zmodSumDef_2 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : auxDef_11798 (zmodSumDef_2 p r m (v : ZMod (p ^ (m + 1))) α) := of_zmod_lem_54 r m _ α
    have hE := zmod_lem_26 (p := p) ι r m v α
    rw [aux_sym_3844.aux_sym_10195, hX (aux_decl_292 (zmodSumDef_2 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.aux_eq_lem_9022 hN,
      S.aux_eq_lem_15536 hγ hu hj', eq_of_nnreal_lem_506 hUI, ← S.aux_eq_lem_8545 hγ _ hj' (aux_lem_10788 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem of_nnreal_lem_457 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    aux_sym_6440.AuxNs5301 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0)
      (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up)
      (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_step_43910 : zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact AuxNs3775.finsupp_sum_lem_3 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).aux_sym_9054 := by
    rw [finsuppSumDef_4, X.aux_eq_lem_7508]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := finsupp_sum_eq_of_nnreal_lem S ι hφ (c := c) hU hUI hX v
  have aux_sym_2202 : zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v = aux_sym_2222 hφ y := hyΦ.symm
  rw [h_step_43910, hneg, aux_sym_2202]
  exact (aux_sym_1256.aux_lem_13510 φ (hφ Unit)).2 hy

end MeasurableMeasureNs92

theorem of_nnreal_lem_90 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y) (hfy : AuxNs3837 p (aux_sym_10075 y U)) :
    zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) =
        (auxDef_3521 hφ (X := X) r).aux_sym_9054 ⊞₂
          ((zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) ⊞₂
              zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) ⊞₂
            (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up)) ∧
      (auxDef_3521 hφ (X := X) r).AuxNs5301
        ((zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) ⊞₂
            zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) ⊞₂
          (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up)) := by
  classical
  have aux_sym_5944 : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω) := MeasurableMeasureNs92.aux_lem_19081 ι
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have hyr : nnrealDef_51 (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := MeasurableMeasureNs92.nnreal_lt_lem_9 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := MeasurableMeasureNs92.nnreal_lt_lem_9 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have aux_sym_6589 := MeasurableMeasureNs92.nnreal_lt_lem_9 (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : auxDef_280 r (m + 1) (aux_sym_9676 U) =
      aux_sym_10075 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    MeasurableMeasureNs92.nnreal_lt_lem_5 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have h_step_43910 : aux_sym_10817 r (m + 1) (aux_sym_9676 U) = aux_sym_10075 (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    MeasurableMeasureNs92.nnreal_lt_lem_5 (fun _ : Fin (r + 1) => r) (m + 1) U
  have h_step_24382 : (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) =
      aux_sym_10075 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    MeasurableMeasureNs92.nnreal_lt_lem_5 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (auxDef_3521 hφ (X := X) r).aux_sym_9054 =
      zmodDef_34 S (m + 1) (aux_sym_10075 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 := by
    rw [(aux_eq_lem_2641 S ι hφ hU hUI ok hX).1, h_step_24382]
  have h_step_39365 := AuxNs4649.aux_lem_6729 S ι hφ (r := r) hU hUI ok hX
  have aux_sym_2423 := MeasurableMeasureNs92.of_nnreal_lem_457 S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have h_step_22266 := MeasurableMeasureNs92.of_nnreal_lem_457 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have aux_sym_10916 := MeasurableMeasureNs92.of_nnreal_lem_457 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have aux_sym_4655 := AuxNs6437.of_measurable_nnreal_lem_25 hyr h_step_14736 hUI
  have h_step_23122 := AuxNs6437.of_measurable_nnreal_lem_25 hu h_step_14736 hUI
  have aux_sym_8498 := AuxNs6437.of_measurable_nnreal_lem_25 hd h_step_14736 hUI
  have tV := AuxNs6437.of_measurable_nnreal_lem_25 aux_sym_6589 h_step_14736 hUI
  have h_step_7148 : auxDef_3059 (m + 1) (aux_sym_10075 (fun i => y (Fin.rev i)) U +
      aux_sym_10075 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← MeasurableMeasureNs92.eq_of_nnreal_lem_51]
    exact AuxNs6437.of_measurable_nnreal_lem_25 (MeasurableMeasureNs92.of_nnreal_lem_317 hyr hu) h_step_14736 hUI
  have a1 := aux_eq_lem_12746 S aux_sym_4655 h_step_23122 aux_sym_5944 (some 0)
  have a2 := aux_eq_lem_12746 S aux_sym_8498 h_step_7148 aux_sym_5944 (some 0)
  have a3 := aux_eq_lem_12746 S aux_sym_4655 tV aux_sym_5944 (some 0)
  simp only [zmodDef_159] at a1 a2 a3
  have e1 : zmodDef_34 S (m + 1) (aux_sym_10075 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂
        (zmodDef_34 S (m + 1) (aux_sym_10075 (fun i => y (Fin.rev i)) U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂
          zmodDef_34 S (m + 1) (aux_sym_10075 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) =
      zmodDef_34 S (m + 1) (aux_sym_10075 (fun i => y (Fin.rev i)) U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂
        zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, MeasurableMeasureNs92.nnreal_lt_lem_7, h_step_43910, a3]
  have kY := MeasureMatrixNs23.of_nnreal_lem_484 S ι hφ hU hUI ok hX hyr
  have h_step_24557 := MeasureMatrixNs23.of_nnreal_lem_484 S ι hφ hU hUI ok hX hu
  have aux_sym_9048 : aux_sym_6440.AuxNs5301 (auxDef_3521 hφ (X := X) r).up (auxDef_3521 hφ (X := X) r).aux_sym_9054
      (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up) :=
    (aux_sym_1256.aux_lem_13510 φ (hφ Unit)).2 (X.aux_lem_31164 _ _).1
  rw [MeasurableMeasureNs92.eq_of_zmod_nnreal_lem_90, hUT, hdn]
  refine ⟨?_, (auxDef_3521 hφ (X := X) r).aux_sym_2786.aux_lem_29127 ((auxDef_3521 hφ (X := X) r).aux_sym_2786.aux_lem_29127 kY h_step_24557) aux_sym_9048⟩
  calc _ = zmodDef_34 S (m + 1) (aux_sym_10075 (fun i => y (Fin.rev i)) U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂
          zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂
          aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up := (h_step_39365.aux_eq_lem_8972 aux_sym_2423).symm
    _ = _ := by rw [← e1]
    _ = _ := h_step_39365.symm.aux_eq_lem_3409 aux_sym_10916.symm (h_step_39365.aux_lem_29127 aux_sym_2423 h_step_22266).symm

end aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349.AuxNs3225
