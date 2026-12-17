module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5352
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : MvpolyEvalStruct4 law V) {q : ℕ} {π : Module.End ℤ V}

theorem aux_lem_28642 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem aux_eq_lem_9593 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have aux_sym_8036 : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v aux_sym_6589 w hw => c.ext aux_sym_6589 hw)).subset ?_
  intro v aux_sym_6589
  obtain ⟨x, hx⟩ := c.aux_sym_4080 v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.aux_sym_6230 hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := aux_lem_28642 c hπ j hx'
  rw [show (π ^ j) v = v from aux_sym_6589] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.aux_sym_6230 hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots aux_sym_8036]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem aux_eq_zero_lem_875 {W : Type} [AddCommGroup W] (φ : W →+ V) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := aux_sym_2075 (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem aux_lem_5597 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end AuxNs3019.AuxNs3294.AuxNs5352

namespace AuxNs3019.AuxNs3294
open Polynomial AuxNs5352

theorem aux_lem_16550 : AuxNs5352 := by
  intro h_step_13420 κ _ _ r n law V _ c q π hq hπ W _ s f hf aux_sym_2075 h_step_30331 hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, h_step_9403⟩ := h_step_13420 κ r n law V c q π hq hπ W s f hf aux_sym_2075 h_step_30331 hfin
    exact ⟨_, F, hF, rfl, h_step_9403⟩
  obtain ⟨F, hF0, h_step_55963, h_step_9403⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG h_step_4985
    rw [h_step_55963]
    exact Nat.find_min' hex ⟨G, hG, rfl, h_step_4985⟩
  refine ⟨F, fun j hj => ?_, h_step_9403⟩
  have h_step_21209 : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ h_step_21209
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, aux_sym_5702, hka, ha⟩ := aux_lem_5597 a'
    obtain ⟨b, aux_sym_1352, aux_sym_8713, hb⟩ := aux_lem_5597 b'
    refine ⟨C aux_sym_1352 * a, C aux_sym_5702 * b, aux_sym_5702 * aux_sym_1352, mul_ne_zero hka aux_sym_8713, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ aux_sym_5702) * C (algebraMap ℤ ℚ aux_sym_1352)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, h_step_18726, ⟨F₁', h_step_13323⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz h_step_18726 h_step_10735 => H z hz h_step_18726 h_step_10735)
    have h_step_22948 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [h_step_13323, mul_zero])
    have h_step_36819 : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => h_step_18726 (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := aux_lem_5597 F₁'
    obtain ⟨H, aux_sym_2565, h_step_22961, hH⟩ := aux_lem_5597 h'
    have hrel : C aux_sym_2565 * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [h_step_13323, hh']
      ring
    have h_step_5959 : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (h_step_21209 (by rw [h, map_zero]))
    have h_step_20950 : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 h_step_5959) h_step_22948 hF₁.symm
    set G := C aux_sym_2565 * F₁
    have h_step_41509 : G ≠ 0 := mul_ne_zero (C_ne_zero.2 h_step_22961) h_step_20950
    have h_step_53182 : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_step_21209 F₁, hF₁, natDegree_C_mul h_step_5959]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_step_21209 F, h_step_13323, natDegree_mul h_step_18726 h_step_22948]
      have aux_sym_7858 : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, h_step_9403, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have h_step_30417 : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (aux_eq_lem_9593 c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have h_step_4985 : ∀ w, aeval π G (f w) = 0 := fun w =>
      aux_eq_zero_lem_875 _ aux_sym_2075 h_step_30417 w
    exact absurd (aux_sym_2099 G h_step_41509 h_step_4985) (not_le.2 h_step_53182)

end AuxNs3019.AuxNs3294
