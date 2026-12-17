module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs
public import Proofs.Galois.GaloisIntermediateFieldDerivation2
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleLe3
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_2482

variable {g d : ℕ} (X : aux_sym_2482 g d) {c : ℕ}

abbrev aux_sym_7840 : aux_sym_4569 X.aux_sym_354 X.L := ((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L X.x)

def AuxNs6201 {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  AuxNs5568 X.aux_sym_7840 (fun i => algebraMap X.K X.L (auxDef_11738 e la i))
    (G.map (mapRingHom (algebraMap X.F X.aux_sym_354)))

def AuxNs295 {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : aux_sym_360 X.aux_sym_354 X.L,
    AuxNs6688 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))) (algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la)))
      (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))) P ∨
    AuxNs6688 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la'))) (algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la')))
      (G'.map (mapRingHom (algebraMap X.F X.aux_sym_354))) P

structure PolyStruct (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  aux_sym_7283 : AuxNs5989 (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * aux_sym_1376 X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem poly_alg_hom_injective_lem_2 :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.aux_sym_354)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.aux_sym_354).injective)

private theorem alg_hom_of_poly_lem_10 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.aux_sym_354))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem alg_hom_eq_lem_163 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (auxDef_2065 s) = auxDef_2065 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem alg_hom_eq_lem_334 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (auxDef_13601 s) = auxDef_13601 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem alg_hom_lem_45 : auxDef_12956 X.aux_sym_354 (algebraMap X.K X.L X.x) :=
  alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental

theorem aux_eq_lem_7087 (hg : 2 ≤ g) : X.aux_sym_7840.degree = (8 * g - 8 : ℕ) := by
  have hd := (aux_eq_lem_6994 (alg_hom_lem_45 (X := X))).1
  rw [X.aux_sym_9579] at hd
  rw [aux_sym_7840, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem alg_hom_eq_lem_294 (i : Fin 3) :
    algebraMap X.K X.L (auxDef_11738 e la i) = auxDef_11738 (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [auxDef_11738, sumDef_201, map_sum]

theorem aux_lem_6792 {G₁ : X.aux_sym_354[X][Y]}
    (h : AuxNs5568 X.aux_sym_7840 (auxDef_11738 (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.aux_sym_354)) = G₁ ∧ X.AuxNs6201 e la G := by
  have hm : auxDef_11738 (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (auxDef_11738 e la i) :=
    funext fun i => (alg_hom_eq_lem_294 i).symm
  rw [hm] at h
  have hp := h.aux_sym_3472
  rw [← alg_hom_eq_lem_163, ← alg_hom_eq_lem_334] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.aux_sym_7831 (F := X.F)
  exact ⟨G₀, hG₀, by rw [AuxNs6201, hG₀]; exact h⟩

theorem AuxNs6201.aux_lem_11925 (h : X.AuxNs6201 e la G) :
    AuxNs2547 (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G := by
  have hc : AuxNs5568 _ _ _ := h
  have hp := hc.aux_sym_3472
  rw [← alg_hom_eq_lem_163, ← alg_hom_eq_lem_334] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.aux_sym_7831 (F := X.F)
  rwa [poly_alg_hom_injective_lem_2 hG₀] at h₀

theorem AuxNs6201.poly_eq_lem_2 (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) : G.natDegree = 8 * g - 8 := by
  have hc : AuxNs5568 _ _ _ := h
  have := hc.poly_eq_lem_2
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective),
    aux_eq_lem_7087 hg] at this
  exact_mod_cast this

theorem AuxNs6201.aux_sym_7283 (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) : AuxNs5989 (8 * g - 8) G := by
  have hc : AuxNs5568 _ _ _ := h
  have ht := hc.fld_1937
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective),
    h.poly_eq_lem_2 hg] at ht
  exact ht.aux_lem_51 (algebraMap X.F X.aux_sym_354).injective

theorem AuxNs6201.aux_sym_356 (h : X.AuxNs6201 e la G) : auxDef_11738 e la 0 ≠ 0 ∧
    aevalAeval (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (derivative G) ≠ 0 ∧
    aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la)) ≠ 0 := by
  have hc : AuxNs5568 _ _ _ := h
  have hy := hc.aux_sym_3472.aux_iff_lem_940.2 hc.aux_sym_4098
  rw [← alg_hom_eq_lem_163, ← alg_hom_eq_lem_334, derivative_map, alg_hom_of_poly_lem_10] at hy
  have hx := (aux_iff_lem_1412 alg_hom_lem_45).1 hc.aux_sym_4098
  rw [← alg_hom_eq_lem_163, ← alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.aux_sym_356.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem aux_lem_18817 (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.aux_sym_4787 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.AuxNs6201 e la G ∧ X.AuxNs6201 e la' G' ∧
      X.AuxNs295 e la la' G G' ∧
      ∀ P : aux_sym_360 X.aux_sym_354 X.L, P.aux_sym_61 (algebraMap X.K X.L (auxDef_11738 e la 0)) + X.aux_sym_7840 P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : auxDef_11738 (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (auxDef_11738 e la i) := funext fun i => (alg_hom_eq_lem_294 i).symm
  have aux_sym_7719 : Submodule.span X.aux_sym_354 (Set.range fun a => algebraMap X.K X.L (e a)) = aux_sym_2217 X.aux_sym_7840 :=
    submodule_alg_hom_eq_lem_2 X.transcendental he
  have hg' : 2 * aux_sym_2928 X.aux_sym_354 X.L + 1 ≤ 8 * g - 8 := by rw [X.aux_sym_9579]; omega
  obtain ⟨la, la', G₁, aux_sym_3778, h₁, h₁', h_step_52772, -, hcov⟩ :=
    poly_aeval_le_of_submodule_lem (aux_eq_lem_7087 hg) hg' (aux_lem_7930 _ c) hc aux_sym_7719
  obtain ⟨G, hG, h_step_32086⟩ := aux_lem_6792 h₁
  obtain ⟨G', hG', h_step_26715⟩ := aux_lem_6792 h₁'
  refine ⟨la, la', G, G', h_step_32086, h_step_26715, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, alg_hom_eq_lem_163, alg_hom_eq_lem_334] using hcov P
  · rw [alg_hom_eq_lem_294]
    exact h_step_52772 P

theorem AuxNs6201.aux_lem_4793 (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) {s : X.K} (hs : s ∈ X.aux_sym_4787 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ AuxNs5989 (8 * g - 8) A ∧
      s / auxDef_11738 e la 0 * aevalAeval (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (derivative G) =
        aevalAeval (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) A := by
  have hc : AuxNs5568 _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.aux_sym_354).injective
  have hs' : algebraMap X.K X.L s ∈ aux_sym_2217 (((1 : ℕ) : ℤ) • X.aux_sym_7840) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, h_step_8192, hqt, hq⟩ :=
    hc.aux_sym_3472.poly_lt_lem_7 hc.fld_1937 hc.aux_sym_4098 ((hc.aux_iff_lem_296 1 _).1 hs')
  have hp := hc.aux_sym_3472
  rw [natDegree_map_eq_of_injective hinj, h.poly_eq_lem_2 hg, Nat.add_sub_cancel_left] at hqt
  rw [← alg_hom_eq_lem_163, ← alg_hom_eq_lem_334] at hp hq
  rw [derivative_map, alg_hom_of_poly_lem_10, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, h_step_4910⟩ := hp.aux_eq_lem_5312 (F := X.F) h_step_8192 hq.symm
  subst hA
  refine ⟨A, ?_, hqt.aux_lem_51 (algebraMap X.F X.aux_sym_354).injective, h_step_4910.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.poly_eq_lem_2 hg] at h_step_8192
  exact h_step_8192

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
