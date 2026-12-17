import Proofs.Finset.LinIndepRingHomAlgHom

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1427
open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def S (R : Subring K) : Subring K[X] := (mapRingHom R.subtype).range

theorem aux_iff_lem_69 {R : Subring K} {a : K[X]} : a ∈ S R ↔ ∀ j, a.coeff j ∈ R := by
  simp only [S, mem_map_range, Subring.range_subtype]

def T (R : Subring K) : Subring K[X][Y] := (mapRingHom (S R).subtype).range

theorem aux_sym_5469 {R : Subring K} {p : K[X][Y]} : p ∈ T R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  simp only [T, mem_map_range, Subring.range_subtype, aux_iff_lem_69]

theorem mem_of_subring_lem_29 {R : Subring K} {a : K} (ha : a ∈ R) : C (C a) ∈ T R :=
  ⟨C ⟨C a, ⟨C ⟨a, ha⟩, by simp⟩⟩, by simp⟩

theorem poly_mem_of_subring_lem (R : Subring K) : (C X : K[X][Y]) ∈ T R := ⟨C ⟨X, ⟨X, by simp⟩⟩, by simp⟩

theorem poly_mem_of_subring_lem_2 (R : Subring K) : (X : K[X][Y]) ∈ T R := ⟨X, by simp⟩

theorem aux_sym_8037 {R : Subring K} {φ : L} {s : Set L} (hφ : φ ∈ s) {a : K[X]} (ha : a ∈ S R) :
    aeval φ a ∈ gen R s := by
  rw [a.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X]
  exact Subring.mul_mem _ (alg_hom_mem_of_subring_lem (aux_iff_lem_69.1 ha j)) (Subring.pow_mem _ (aux_sym_6336 hφ) _)

variable {m : ℕ}

theorem aux_mem_lem_1421 (c : AuxStruct121 K L m) {R : Subring K} {p : K[X][Y]} (hp : p ∈ T R) : c.val p ∈ gen R {c.φ, c.z} := by
  simp only [AuxStruct121.val]
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aux_sym_8037 (by simp) (aux_iff_lem_69.2 fun j => aux_sym_5469.1 hp i j))
    (Subring.pow_mem _ (aux_sym_6336 (by simp)) _)

theorem aux_lem_21468 (c : AuxStruct121 K L m) {R : Subring K} {y : L} (hy : y ∈ gen R {c.φ, c.z}) :
    ∃ p ∈ T R, c.val p = y := by
  have : gen R {c.φ, c.z} ≤ (T R).map (aevalAeval c.φ c.z).toRingHom := by
    refine aux_lem_7105.2 ⟨fun a ha => ⟨C (C a), mem_of_subring_lem_29 ha, by simp⟩, ?_⟩
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, poly_mem_of_subring_lem R, by simp⟩, ⟨X, poly_mem_of_subring_lem_2 R, by simp⟩⟩
  obtain ⟨p, hp, e⟩ := this hy
  exact ⟨p, hp, e⟩

theorem reduce (c : AuxStruct121 K L m) {R : Subring K} (monic : c.G.Monic) (root : c.val c.G = 0) (hG : c.G ∈ T R)
    {p : K[X][Y]} (hp : p ∈ T R) : ∃ r ∈ T R, r.degree < c.G.degree ∧ c.val r = c.val p := by
  refine ⟨p %ₘ c.G, ?_, degree_modByMonic_lt p monic, ?_⟩
  · obtain ⟨p₀, e₀⟩ := hp; obtain ⟨G₀, e₁⟩ := hG
    have m₀ : G₀.Monic := monic_of_injective (S R).subtype_injective (by
      have e := e₁; simp only [coe_mapRingHom] at e; rw [e]; exact monic)
    refine ⟨p₀ %ₘ G₀, ?_⟩
    simp only [coe_mapRingHom] at e₀ e₁ ⊢
    rw [map_modByMonic _ m₀, e₀, e₁]
  · have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
    simp only [AuxStruct121.val] at root ⊢
    rw [map_add, map_mul, root, zero_mul, add_zero] at this
    exact this

section field
variable (c : AuxStruct121 K L m)

abbrev α : K[X] →+* K⟮c.φ⟯ := (aeval (AdjoinSimple.gen K c.φ)).toRingHom

theorem aeval_eq_of_poly_lem_54 (a : K[X]) : (α c a : L) = aeval c.φ a := by
  have := aeval_algHom_apply (K⟮c.φ⟯).val (AdjoinSimple.gen K c.φ) a
  simpa using this.symm

theorem aux_injective_lem_19 (tr : Transcendental K c.φ) : Function.Injective (α c) := fun a b e => by
  have := congrArg (fun x : K⟮c.φ⟯ => (x : L)) e
  simp only [aeval_eq_of_poly_lem_54] at this
  exact transcendental_iff_injective.1 tr this

theorem aeval_lem_43 (p : K[X][Y]) : aeval c.z (p.map (α c)) = c.val p := by
  have : ((aeval c.z : K⟮c.φ⟯[X] →ₐ[K⟮c.φ⟯] L).toRingHom.comp (mapRingHom (α c))) =
      (aevalAeval c.φ c.z : K[X][Y] →ₐ[K] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
    · simp
  exact congrArg (fun f => f p) this

theorem finrank_lt_lem_2 (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) :
    0 < finrank K⟮c.φ⟯ L := by
  by_contra h0
  have h1 : c.G = 1 := eq_one_of_monic_natDegree_zero monic (by omega)
  rw [h1] at root
  simp [AuxStruct121.val] at root

theorem poly_lem (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    IsIntegral K⟮c.φ⟯ c.z ∧ (minpoly K⟮c.φ⟯ c.z).natDegree = c.G.natDegree := by
  have : FiniteDimensional K⟮c.φ⟯ L := Module.finite_of_finrank_pos (finrank_lt_lem_2 c monic degree root)
  have hz : IsIntegral K⟮c.φ⟯ c.z := .of_finite _ _
  have htop : K⟮c.φ⟯⟮c.z⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact top
  refine ⟨hz, ?_⟩
  rw [degree, ← adjoin.finrank hz, htop, finrank_top']

theorem aux_iff_lem_35 (tr : Transcendental K c.φ) (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) (p : K[X][Y]) : c.val p = 0 ↔ c.G ∣ p := by
  obtain ⟨hz, aux_sym_8921⟩ := poly_lem c monic degree root top
  constructor
  · intro h0
    rw [← modByMonic_eq_zero_iff_dvd monic]
    by_contra hr
    have e : c.val (p %ₘ c.G) = 0 := by
      have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
      simp only [AuxStruct121.val] at root h0 ⊢
      rw [map_add, map_mul, root, zero_mul, add_zero, h0] at this
      exact this
    have hr' : (p %ₘ c.G).map (α c) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff (aux_injective_lem_19 c tr)]
    have h1 := minpoly.degree_le_of_ne_zero K⟮c.φ⟯ c.z hr' (by rw [aeval_lem_43]; exact e)
    rw [degree_map_eq_of_injective (aux_injective_lem_19 c tr)] at h1
    have h2 := degree_modByMonic_lt p monic
    rw [degree_eq_natDegree (minpoly.ne_zero hz), aux_sym_8921, ← degree_eq_natDegree monic.ne_zero] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · rintro ⟨q, rfl⟩
    simp only [AuxStruct121.val] at root ⊢
    rw [map_mul, root, zero_mul]

theorem ne_zero_of_poly_finrank_lem [CharZero K] (tr : Transcendental K c.φ) (monic : c.G.Monic)
    (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    c.val (derivative c.G) ≠ 0 := by
  intro h
  have hd := (aux_iff_lem_35 c tr monic degree root top _).1 h
  have n0 : c.G.natDegree ≠ 0 := by rw [degree]; exact (finrank_lt_lem_2 c monic degree root).ne'
  have aux_sym_8036 : derivative c.G ≠ 0 := fun h' => n0 (derivative_eq_zero.1 h')
  have h1 := Polynomial.natDegree_le_of_dvd hd aux_sym_8036
  have h2 := natDegree_derivative_lt n0
  omega

end field
end aux_sym_5167.AuxNs99.AuxNs1427
