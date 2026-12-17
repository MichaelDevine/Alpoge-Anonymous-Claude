module
public import Proofs.Matrix.MatrixRingHomAlgHomExists
public import Proofs.General.AuxLemmas604

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

namespace AuxNs2442

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮}
  {Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim}

private theorem sum_eq_lem_189 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_eq_lem_558 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_of_prime_lem (aux_sym_6589 : algHomPrimeSumDef) (p : ℕ) [Fact p.Prime] [CharP k p] (η : AuxStruct270 𝒜 Λ)
    {P₀ : AuxNs214 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : AuxNs214 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : auxDef_1948 η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.fld_139 + (𝒮.rank + 1) * 𝒮.aux_sym_4039 = b)
    (t : kˣ) (z : k) (l : AuxNs214 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.aux_sym_930 t).alg_hom_fld_27 (P₀ l f e) + z • ∑ i, (𝒜.aux_sym_930 t).alg_hom_fld_27 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.fld_1684 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.aux_sym_930 t).alg_hom_fld_27 (P l f e i) =
        (t : k) ^ (p * (𝒮.fld_1684 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.aux_sym_3970.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.fld_139) ^ 𝒮.rank * ((t : k) ^ 𝒮.aux_sym_4039) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.fld_139) ^ 𝒮.rank * (t ^ 𝒮.aux_sym_4039) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := AuxNs5733.eq_zero_of_alg_hom_prime_lem p 𝒜.gen f (𝒜.fld_2763 f)
    (𝒜.gen.coord ((𝒜.aux_sym_930 t).alg_hom_fld_27 (P₀ l f e) + z • ∑ i, (𝒜.aux_sym_930 t).alg_hom_fld_27 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.fld_1684 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.aux_sym_930 t).alg_hom_fld_27 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.fld_1684 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', aux_sym_5513, aux_sym_1515, h_step_39156⟩ := aux_lem_5205 aux_lem_24590 aux_lem_5735 p _ _ _ _ _ _ _ _
        𝒜.gen.aux_sym_3970 𝒜.aux_sym_3532 (𝒜.aux_sym_930 t).toAuxStruct202 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v aux_sym_6589 => by rw [(𝒜.aux_sym_930 t).fld_2482 d v aux_sym_6589, hunit]) hϖ
      have h₁ := aux_sym_6589 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.aux_sym_930 t).toAuxStruct202 η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.fld_139)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.aux_sym_4039))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.aux_sym_930 t).compatible
        (fun e => by rw [η.aux_sym_930 t e]; funext i; rw [Algebra.smul_def]) aux_sym_5513 h_step_39156 l f e
      have h₂ := aux_sym_6589 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (aux_sym_2482.AuxStruct202.aux_sym_169 _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [aux_sym_2482.AuxStruct202.aux_sym_169], fun l ω => by
          rw [aux_sym_2482.AuxStruct202.aux_eq_lem_13195]; simp [aux_sym_2482.AuxStruct202.aux_sym_169]⟩
        (fun e => by simp [aux_sym_2482.AuxStruct202.aux_sym_169]) hδ hϖ.aux_sym_169 l f e
      simp only [aux_sym_2482.AuxStruct202.aux_sym_169, RingHom.id_apply, one_pow, one_mul] at h₂
      have h_step_34727 := fun i => aux_sym_1515 _ (𝒜.alg_hom_fld_2 f i)
      simp only [(𝒜.aux_sym_930 t).fld_1938, h_step_34727, 𝒜.gen.alg_hom_fld_30,
        (𝒜.aux_sym_930 t).fld_1172 _ _ (𝒮.fld_1201 f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sum_eq_lem_189] at h₁
      rw [sum_eq_lem_558]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.fld_1684 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.fld_1684) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        sumDef_46 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.aux_sym_10295 (sub_eq_zero.1 hc.1), fun i => 𝒜.aux_sym_10295 (sub_eq_zero.1 (hc.2 i))⟩

end AuxNs2442

open AuxNs2442 in
public theorem aux_lem_6800 : AuxNs2442 := by
  intro aux_sym_6589 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have aux_sym_9897 := fun t z => sum_of_prime_lem aux_sym_6589 p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.aux_sym_930 t).alg_hom_fld_27 (P l f e i) = (t : k) ^ (p * 𝒮.fld_1684 + b) • P l f e i := by
    intro t i
    have h := (aux_sym_9897 t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.aux_sym_930 t).alg_hom_fld_27 (P₀ l f e) = (t : k) ^ (p * (𝒮.fld_1684 + 1) + b) • P₀ l f e := by
    intro t; simpa using (aux_sym_9897 t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.aux_sym_930 t).alg_hom_fld_27 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases aux_sym_3219 k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.aux_sym_930 t).alg_hom_fld_27, (𝒜.aux_sym_930 t).fld_1172, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (aux_sym_9897 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end aux_sym_5167.aux_sym_6953.AuxNs6656
