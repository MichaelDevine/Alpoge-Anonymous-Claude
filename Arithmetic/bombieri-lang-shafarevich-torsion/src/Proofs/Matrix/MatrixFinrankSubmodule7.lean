import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

namespace AuxNs96

section h_step_3902

variable {g : ℕ}

noncomputable def matrixLinearMapRingHomDef_2 (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := aux_sym_5201 Ω
  map_add' a b := by
    ext i
    simp only [aux_sym_5201, aux_sym_822, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [aux_sym_5201, aux_sym_822, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem eq_of_matrix_complex_lem_283 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : matrixLinearMapRingHomDef_2 Ω a = aux_sym_5201 Ω a := rfl

theorem injective_of_matrix_complex_lem_2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) : Function.Injective (matrixLinearMapRingHomDef_2 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [eq_of_matrix_complex_lem_283, aux_sym_5201, aux_sym_822, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra aux_sym_8036
    have := h.2.dotProduct_mulVec_pos aux_sym_8036
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [eq_of_matrix_complex_lem_283, aux_sym_5201, aux_sym_822, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, aux_sym_822] using this
  exact Prod.ext h1 h2

theorem finrank_eq_lem : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def matrixLinearMapComplexDef_19 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (matrixLinearMapRingHomDef_2 Ω) ⟨injective_of_matrix_complex_lem_2 h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_eq_lem).1 (injective_of_matrix_complex_lem_2 h)⟩

noncomputable def aux_sym_7863 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (matrixLinearMapComplexDef_19 h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (matrixLinearMapComplexDef_19 h).toLinearMap

theorem complex_eq_of_matrix_lem_30 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (v : V (Fin g)) :
    aux_sym_5201 Ω (aux_sym_7863 h v) = Complex.I • aux_sym_5201 Ω v := by
  have := (matrixLinearMapComplexDef_19 h).apply_symm_apply (Complex.I • aux_sym_5201 Ω v)
  exact this

theorem eq_of_matrix_complex_lem_22 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) {v w : V (Fin g)} (hw : aux_sym_5201 Ω w = Complex.I • aux_sym_5201 Ω v) :
    w = aux_sym_7863 h v :=
  injective_of_matrix_complex_lem_2 h (by rw [eq_of_matrix_complex_lem_283, eq_of_matrix_complex_lem_283, hw, complex_eq_of_matrix_lem_30])

theorem submodule_eq_lem_56 : Submodule.span ℝ (Set.range (aux_sym_152 : aux_sym_9092 (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • aux_sym_152 ((Pi.single i 1, 0) : aux_sym_9092 (Fin g)) +
      ∑ i, x.2 i • aux_sym_152 ((0, Pi.single i 1) : aux_sym_9092 (Fin g)) := by
    ext j <;> simp only [aux_sym_152, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end h_step_3902

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {Y : AuxNs3983 g' k' Γ}

theorem aux_eq_lem_11242 (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (aux_sym_7863 Y.aux_sym_5808 w) = aux_sym_7863 X.aux_sym_5808 (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine eq_of_matrix_complex_lem_22 X.aux_sym_5808 ?_
  rw [hN, complex_eq_of_matrix_lem_30, hN, mulVec_smul]

def aux_sym_3863 (φ : Hom Y X) : Submodule ℚ (aux_sym_9092 (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).aux_sym_1762

theorem submodule_mem_lem_26 (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (aux_sym_152 '' (aux_sym_3863 φ : Set (aux_sym_9092 (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (aux_sym_152 : aux_sym_9092 (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (aux_sym_152 '' (aux_sym_3863 φ : Set (aux_sym_9092 (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).aux_sym_1762 c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show aux_sym_152 (ρ.aux_sym_1762 (φ.aux_sym_1762 c)) = ρ.real (φ.real (aux_sym_152 c))
    rw [φ.fld_2614, ρ.fld_2614]
  exact key (submodule_eq_lem_56 ▸ Submodule.mem_top)

theorem aux_eq_lem_8864 (a b : aux_sym_9092 (Fin g)) : aux_sym_152 (a + b) = aux_sym_152 a + aux_sym_152 b := map_add linearMapDef_43 a b

theorem aux_eq_zero_lem_1114 : aux_sym_152 (0 : aux_sym_9092 (Fin g)) = 0 := map_zero linearMapDef_43

theorem aux_lem_404 (φ : Hom Y X) : matrixSubmoduleComplexDef X.Ω (aux_sym_3863 φ) := by
  intro v aux_sym_6589 w hw
  rw [eq_of_matrix_complex_lem_22 X.aux_sym_5808 hw]
  have key : Submodule.span ℝ (aux_sym_152 '' (aux_sym_3863 φ : Set (aux_sym_9092 (Fin g)))) ≤
      (Submodule.span ℝ (aux_sym_152 '' (aux_sym_3863 φ : Set (aux_sym_9092 (Fin g))))).comap (aux_sym_7863 X.aux_sym_5808) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : aux_sym_9092 (Fin g) =>
      aux_sym_7863 X.aux_sym_5808 (aux_sym_152 u) ∈ Submodule.span ℝ (aux_sym_152 '' (aux_sym_3863 φ : Set (aux_sym_9092 (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show aux_sym_7863 X.aux_sym_5808 (aux_sym_152 (ρ.aux_sym_1762 (φ.aux_sym_1762 c))) ∈ _
      rw [← ρ.fld_2614, ← φ.fld_2614, ← aux_eq_lem_11242 ρ, ← aux_eq_lem_11242 φ]
      exact submodule_mem_lem_26 φ ρ _
    · rw [aux_eq_zero_lem_1114, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [aux_eq_lem_8864, map_add]
      exact add_mem hx hy
  exact key aux_sym_6589

theorem aux_lem_11178 : matrixSubmoduleComplexDef X.Ω ⊥ := by
  intro v aux_sym_6589 w hw
  have aux_sym_10642 : v = 0 := by
    simpa [aux_eq_zero_lem_1114] using aux_sym_6589
  rw [eq_of_matrix_complex_lem_22 X.aux_sym_5808 hw, aux_sym_10642, map_zero]
  exact zero_mem _

theorem aux_lem_9346 (cut : AuxNs4974) (X : AuxNs3983 g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (h_step_20693 : ν ≠ 0) (hs : AuxNs2341 X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.auxDef_170 := by
  intro ha
  have ne : (⊥ : Submodule ℚ (aux_sym_9092 (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : aux_sym_9092 (Fin g)) ∈ (⊥ : Submodule ℚ (aux_sym_9092 (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : aux_sym_9092 (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, aux_sym_5656, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne h_step_20693 aux_lem_11178
  refine F₀ (hs r r₀ aux_sym_5656 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.aux_mem_lem_2211 ha

theorem aux_eq_lem_11637 (cut : AuxNs4974) (X : AuxNs3983 g k Γ) (a : V (Fin g)) (ν : ℕ) (h_step_20693 : ν ≠ 0)
    (hs : AuxNs2341 X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.auxDef_170) : aux_sym_3863 φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, aux_sym_5656, F, F₀, hF, hz⟩ := cut g k Γ X (aux_sym_3863 φ) ν ne h_step_20693 (aux_lem_404 φ)
  refine F₀ (hs r r₀ aux_sym_5656 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (submodule_mem_lem_26 φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.aux_mem_lem_2211 hb

def auxDef_3484 (X : AuxNs3983 g k Γ) (σ : Γ) (p : ℕ) (x : aux_sym_9092 (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : aux_sym_9092 (Fin g) ⧸ X.lattice) - (x : aux_sym_9092 (Fin g) ⧸ X.lattice)) = 0

theorem aux_lem_5236 {σ : Γ} {p : ℕ} {x y : aux_sym_9092 (Fin g)} (hx : auxDef_3484 X σ p x) (hy : auxDef_3484 X σ p y) :
    auxDef_3484 X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : aux_sym_9092 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : aux_sym_9092 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem of_prime_lem_104 {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.auxDef_9319 σ p) (ψ : Hom Y X) (c : aux_sym_9092 (Fin g')) :
    auxDef_3484 X σ p (ψ.aux_sym_1762 c) := by
  obtain ⟨m₁, h_step_8115, hm₁⟩ := AuxNs4764.aux_lem_29426 c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', h_step_47120⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero h_step_8115) p hp.one_lt.ne'
  have aux_sym_1175 : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 aux_sym_1175
  have h_step_38147 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : aux_sym_9092 (Fin g')) : aux_sym_9092 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [h_step_47120]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_step_38147 u
  have aux_sym_4550 := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : aux_sym_9092 (Fin g')) : aux_sym_9092 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [h_step_47120]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem h_step_38147 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : aux_sym_9092 (Fin g')))
  have aux_sym_8710 := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : aux_sym_9092 (Fin g')) : aux_sym_9092 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, aux_sym_4550, aux_sym_8710]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem of_prime_lem_62 {φ : Hom Y X} (htop : aux_sym_3863 φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.auxDef_9319 σ p) : X.auxDef_9319 σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ aux_sym_3863 φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : auxDef_3484 X σ p x := by
    refine Submodule.iSup_induction _ (motive := auxDef_3484 X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact of_prime_lem_104 hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact aux_lem_5236 hx hy
  have hn' : n • (X.action σ (x : aux_sym_9092 (Fin g) ⧸ X.lattice) - (x : aux_sym_9092 (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have aux_sym_1175 : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : aux_sym_9092 (Fin g) ⧸ X.lattice) - (x : aux_sym_9092 (Fin g) ⧸ X.lattice)) ∣ 1 :=
    aux_sym_1175.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end AuxNs96

theorem aux_sym_10485 : AuxNs4974 → AuxNs96 := by
  intro cut g k Γ X a ν g₀ h_step_20693 hs
  refine ⟨AuxNs96.aux_lem_9346 cut X a ν g₀ h_step_20693 hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact AuxNs96.of_prime_lem_62 (AuxNs96.aux_eq_lem_11637 cut X a ν h_step_20693 hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end AuxNs4304.AuxNs98
