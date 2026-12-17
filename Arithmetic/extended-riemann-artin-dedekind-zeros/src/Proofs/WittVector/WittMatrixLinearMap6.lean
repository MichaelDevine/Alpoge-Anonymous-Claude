module

public import Proofs.Matrix.MatrixZmodNnreal3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureMatrixSubmodule10
public import Proofs.Measure.MeasureZmodPrime67
public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def aux_sym_269 (v : AuxNs5926 p) : ℕ →₀ aux_sym_7932 p := v.mapRange WittVector.constantCoeff (map_zero _)

private def aux_decl_260 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* aux_sym_7932 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (aux_sym_7932 p)

private def linearMapFinsuppDef_2 (g : aux_sym_2902 p m) : (ℕ →₀ aux_sym_7932 p) →ₗ[aux_sym_7932 p] (ℕ →₀ aux_sym_7932 p) :=
  Finsupp.linearCombination (aux_sym_7932 p) fun l => (g.1 (aux_sym_253 l)).mapRange (aux_decl_260 p m) (map_zero _)

private theorem eq_of_zmod_lem_68 (x : ZMod (p ^ (m + 1))) : aux_decl_260 p m x = (x.val : aux_sym_7932 p) := by
  rw [aux_decl_260, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem aux_lem_30566 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) :
    linearMapFinsuppDef_2 g (a.mapRange (aux_decl_260 p m) (map_zero _)) = (g.1 a).mapRange (aux_decl_260 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, linearMapFinsuppDef_2, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : aux_sym_7019 p m) = c • aux_sym_253 l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem aux_eq_lem_6240 (g : aux_sym_2902 p m) (x : ℕ →₀ aux_sym_7932 p) : linearMapFinsuppDef_2 g⁻¹ (linearMapFinsuppDef_2 g x) = x := by
  have : (linearMapFinsuppDef_2 g⁻¹).comp (linearMapFinsuppDef_2 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : linearMapFinsuppDef_2 g (Finsupp.single l c) = c • (g.1 (aux_sym_253 l)).mapRange (aux_decl_260 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, aux_lem_30566]
    have : (g⁻¹).1 (g.1 (aux_sym_253 l)) = aux_sym_253 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ aux_sym_7932 p) →ₗ[aux_sym_7932 p] (ℕ →₀ aux_sym_7932 p) => f x) this

private theorem aux_lem_1430 (g : aux_sym_2902 p m) (v : AuxNs5926 p) : aux_sym_269 (sumDef_236 g v) = linearMapFinsuppDef_2 g (aux_sym_269 v) := by
  unfold aux_sym_269
  rw [linearMapFinsuppDef_2, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    sumDef_236]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, auxDef_546, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, eq_of_zmod_lem_68]

private theorem aux_iff_lem_1456 (v : AuxNs5926 p) : v.auxDef_149 ↔ aux_sym_269 v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_7932 p)).ne_zero
    exact this (by simpa [aux_sym_269] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [aux_sym_269] using hl)⟩

private theorem aux_lem_9191 (g : aux_sym_2902 p m) {v : AuxNs5926 p} (aux_sym_6589 : v.auxDef_149) : (sumDef_236 g v).auxDef_149 := by
  rw [aux_iff_lem_1456] at aux_sym_6589 ⊢
  intro h
  rw [aux_lem_1430] at h
  exact aux_sym_6589 (by rw [← aux_eq_lem_6240 g (aux_sym_269 v), h, map_zero])

private theorem aux_ne_zero_lem_238 {A : Type} [Fintype A] (k : A) : aux_sym_6703 A k ≠ 0 := Nat.succ_ne_zero _

private theorem aux_lem_24868 {A : Type} [Fintype A] (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) = r k := by
  classical
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply, (aux_sym_6703 A).injective.eq_iff]

private theorem aux_eq_zero_lem_1978 {A : Type} [Fintype A] (r : A → AuxNs265 p) {l : ℕ} (hl : ∀ k, aux_sym_6703 A k ≠ l) :
    finsuppSumDef_2 r l = 0 := by
  classical
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, hl]

private theorem of_matrix_lem_322 {A σ : Type} [Fintype A] {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨aux_sym_6703 A k, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem zmod_lem_37 (n : ℤ) :
    (p : AuxNs265 p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : AuxNs265 p) - (n : AuxNs265 p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : AuxNs265 p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : AuxNs265 p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : AuxNs265 p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem sum_eq_of_zmod_lem_7 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (aux_sym_253 (aux_sym_6703 A γ) : aux_sym_7019 p m)) (aux_sym_6703 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (aux_sym_6703 A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem sum_eq_zero_of_zmod_lem {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, aux_sym_6703 A β ≠ l) :
    (∑ γ, c γ • (aux_sym_253 (aux_sym_6703 A γ) : aux_sym_7019 p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem sum_eq_lem_377 (g : aux_sym_2902 p m) {A : Type} [Fintype A] (r : A → AuxNs265 p) :
    sumDef_236 g (finsuppSumDef_2 r) = ∑ k, r k • auxDef_546 (g.1 (aux_sym_253 (aux_sym_6703 A k))) := by
  rw [sumDef_236, finsuppSumDef_2, ← Finsupp.sum_finsetSum_index (h := fun l x => x • auxDef_546 (g.1 (aux_sym_253 l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section AuxNs4456
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : aux_sym_2902 p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (aux_sym_253 (aux_sym_6703 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (aux_sym_253 (aux_sym_6703 A' β) : aux_sym_7019 p m))
include hg

private theorem aux_eq_zero_lem_458 (r : A → AuxNs265 p) {l : ℕ} (hl : ∀ β, aux_sym_6703 A' β ≠ l) : sumDef_236 g (finsuppSumDef_2 r) l = 0 := by
  rw [sum_eq_lem_377, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, auxDef_546, Finsupp.mapRange_apply, hg, sum_eq_zero_of_zmod_lem _ hl]
  simp

private theorem of_matrix_lem_325 (w : Matrix σ A (AuxNs265 p)) (α : σ) :
    (sumDef_236 g (finsuppSumDef_2 (w α))).aux_decl_141 (m + 1) (finsuppSumDef_2 ((w * L.map (Int.cast : ℤ → AuxNs265 p)) α)) := by
  intro l
  by_cases hl : ∃ β, aux_sym_6703 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [aux_lem_24868, Matrix.mul_apply, sum_eq_lem_377, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, auxDef_546, Finsupp.mapRange_apply, hg, sum_eq_of_zmod_lem_7, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (zmod_lem_37 _) _
  · simp only [not_exists] at hl
    rw [aux_eq_zero_lem_458 g L hg _ hl, aux_eq_zero_lem_1978 _ hl, sub_zero]
    exact dvd_zero _
end AuxNs4456

theorem aux_lem_23428 : matrixZmodSumDef_3 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a aux_sym_5944 h_step_10613 hw
  obtain ⟨g, aux_sym_6713, aux_sym_6347, hg⟩ := names p m Z L aux_sym_5944 h_step_10613
  have image : ∀ k, aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, aux_sym_4243, aux_sym_1256.aux_sym_7945.aux_lem_17585]
    funext ω
    simp only [aux_decl_574, Function.comp_apply, aux_sym_1256.aux_sym_378]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z aux_sym_5944 β]
    rfl
  unfold nnrealFinsetDef_5
  rw [aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  refine congrArg _ (funext fun α => ?_)
  rw [aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have aux_sym_10642 : finsuppSumDef_2 (w α) 0 = 0 := aux_eq_zero_lem_1978 _ aux_ne_zero_lem_238
  have hvU := of_matrix_lem_322 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsuppSumDef_2 (w α) l ≠ 0 →
      aux_decl_574 (aux_decl_333 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 l : aux_sym_7019 p m)) =
        aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, aux_sym_6703 A k = l := by
      by_contra hn
      exact hl (aux_eq_zero_lem_1978 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ h_step_10613 k, image k]
  rw [move p W D S U lam m hU hI ok R (aux_decl_333 m Z) _ g (finsuppSumDef_2 (w α)) _ aux_sym_10642 hvU hj aux_sym_6713 aux_sym_6347 compat,
    R.Λ.congr _ _ _ (aux_eq_zero_lem_458 g L hg _ aux_ne_zero_lem_238) (aux_eq_zero_lem_1978 _ aux_ne_zero_lem_238)
      (aux_lem_9191 g hvU) hj (of_matrix_lem_325 g L hg w α)]

end aux_sym_10207.AuxNs2450.AuxNs4129
