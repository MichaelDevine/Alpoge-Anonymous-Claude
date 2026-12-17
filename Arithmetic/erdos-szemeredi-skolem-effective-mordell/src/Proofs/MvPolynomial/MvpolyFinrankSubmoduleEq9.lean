module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

theorem finsupp_eq_lem_78 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

def finsetFinsuppDef_3 (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = u

theorem finsupp_iff_lem_2 {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ finsetFinsuppDef_3 a b u ↔ Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = u := by
  unfold finsetFinsuppDef_3
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [finsupp_eq_lem_78] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem aux_lem_11781 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (aux_sym_5167.AuxNs191.wt a b) u =
      restrictSupport K (↑(finsetFinsuppDef_3 a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, finsupp_iff_lem_2 ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (finsupp_iff_lem_2 ha hb d).1 (hs (mem_support_iff.2 hd))

theorem aux_lem_18287 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (aux_sym_5167.AuxNs191.wt a b) u) := by
  rw [aux_lem_11781 K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_card_eq_lem_11 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (aux_sym_5167.AuxNs191.wt a b) u) = (finsetFinsuppDef_3 a b u).card := by
  rw [aux_lem_11781 K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem card_le_lem_11 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((finsetFinsuppDef_3 a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (finsetFinsuppDef_3 a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [finsupp_iff_lem_2 ha hb, finsupp_eq_lem_78] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have aux_sym_3024 : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, aux_sym_3024]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem card_le_of_coprime_lem_2 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (finsetFinsuppDef_3 a b w).card ≤ (finsetFinsuppDef_3 a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := finsetFinsuppDef_3 a b w) fun d => d 0 < n * b
  have hlt := card_le_lem_11 (w := w) (n := n) ha hb hab
  have aux_sym_1561 : ((finsetFinsuppDef_3 a b w).filter fun d => ¬ d 0 < n * b).card ≤ (finsetFinsuppDef_3 a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [finsupp_iff_lem_2 ha hb, finsupp_eq_lem_78] at e
      rw [Finset.mem_coe, finsupp_iff_lem_2 ha hb, finsupp_eq_lem_78]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have aux_sym_1247 : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le aux_sym_1247, heq]
  omega

theorem card_le_of_coprime_lem {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (finsetFinsuppDef_3 a b w).card ≤ n := by
  have aux_sym_3246 : ((finsetFinsuppDef_3 a b w).filter fun d => d 0 < n * b) = finsetFinsuppDef_3 a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [finsupp_iff_lem_2 ha hb, finsupp_eq_lem_78] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← aux_sym_3246]
  exact card_le_lem_11 ha hb hab

theorem aux_lem_27163 : linearMapPrimeCoprimeDef := by
  intro p _ a b δ m w h ha hb hab aux_sym_2075 aux_sym_8602 hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' aux_sym_2075).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) w
  let I : Submodule (aux_sym_7328 p) (aux_sym_7579 p) := (Ideal.span {h ^ m}).restrictScalars (aux_sym_7328 p)
  let aux_sym_4462 : Submodule (aux_sym_7328 p) V := I.comap V.subtype
  haveI : FiniteDimensional (aux_sym_7328 p) V := aux_lem_18287 (aux_sym_7328 p) ha hb w
  have hV : Module.finrank (aux_sym_7328 p) V = (finsetFinsuppDef_3 a b w).card := finrank_card_eq_lem_11 (aux_sym_7328 p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank aux_sym_4462
  have hq : Module.finrank (aux_sym_7328 p) (V ⧸ aux_sym_4462) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (aux_sym_7328 p) V' := aux_lem_18287 (aux_sym_7328 p) ha hb (w - n * b * a)
      have h_step_14838 : ∀ g : V', h ^ m * (g : aux_sym_7579 p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[aux_sym_7328 p] aux_sym_4462 :=
        LinearMap.codRestrict aux_sym_4462
          (LinearMap.codRestrict V ((LinearMap.mulLeft (aux_sym_7328 p) (h ^ m)).comp V'.subtype) h_step_14838)
          (fun g => by
            simp only [aux_sym_4462, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : aux_sym_7579 p) = h ^ m * (g' : aux_sym_7579 p) := congrArg (fun x : aux_sym_4462 => ((x : V) : aux_sym_7579 p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m aux_sym_8602) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (aux_sym_7328 p) V' = (finsetFinsuppDef_3 a b (w - n * b * a)).card := finrank_card_eq_lem_11 (aux_sym_7328 p) ha hb (w - n * b * a)
      have h3 := card_le_of_coprime_lem_2 ha hb hab hw
      omega
    · have h3 := card_le_of_coprime_lem (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ aux_sym_4462) →ₗ[aux_sym_7328 p] (Fin n → aux_sym_7328 p), Function.Injective j := by
    let e := (Module.finBasis (aux_sym_7328 p) (V ⧸ aux_sym_4462)).equivFun
    let ext : (Fin (Module.finrank (aux_sym_7328 p) (V ⧸ aux_sym_4462)) → aux_sym_7328 p) →ₗ[aux_sym_7328 p] (Fin n → aux_sym_7328 p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (aux_sym_7328 p) (V ⧸ aux_sym_4462) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : aux_sym_7579 p →ₗ[aux_sym_7328 p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (aux_sym_5167.AuxNs191.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ aux_sym_4462.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (aux_sym_4462.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : aux_sym_4462.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ aux_sym_4462 := by
    rw [← Submodule.ker_mkQ aux_sym_4462, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : aux_sym_7579 p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : aux_sym_7579 p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end aux_sym_5167.AuxNs191.aux_sym_9507
