module
public import Proofs.General.AuxLemmas67

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField aux_sym_5167.aux_sym_10678.Core

theorem eq_of_ring_hom_lem_392 {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (aux_sym_3563 c x) = aux_sym_3563 c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [aux_sym_3563]
  · rcases i with g | l <;> simp [aux_sym_3563]

private theorem alg_hom_eq_lem_177 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (aux_sym_3563 c t) = aux_sym_3563 c (fun l => (t l : L)) := by
  rw [eq_of_ring_hom_lem_392]; congr 1

theorem alg_hom_eq_of_number_field_mvpoly_lem_2 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (aux_sym_3563 c t P) = aux_sym_3563 c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, alg_hom_eq_lem_177]

private theorem alg_hom_eval_eq_of_mvpoly_lem_6 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (aux_sym_3563 c t)).eval₂ (algebraMap ℚ L) x = aux_sym_7206 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, alg_hom_eq_lem_177]; rfl

theorem aeval_of_number_field_mvpoly_lem {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (aux_sym_3563 c t)) / ((aux_sym_3563 c t D : ℚ) : L) =
      aux_sym_7206 c (fun l => (t l : L)) x P / aux_sym_3563 c (fun l => (t l : L)) D := by
  rw [aeval_def, alg_hom_eval_eq_of_mvpoly_lem_6, ← alg_hom_eq_of_number_field_mvpoly_lem_2, eq_ratCast]

private theorem mvpoly_lem_187 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ) (ht : t' ∘ aux_sym_6542 = t) :
    (aux_sym_3563 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (aux_sym_6542 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (aux_sym_3563 c t) := by
  subst ht
  rw [alg_hom_eq_lem_177]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [aux_sym_3563]
  · rcases i with g | l <;> simp [aux_sym_3563, aux_sym_6542]

theorem mvpoly_alg_hom_eq_of_number_field_lem {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ) (ht : t' ∘ aux_sym_6542 = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (aux_sym_6542 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (aux_sym_3563 c fun l => (t' l : L)) = (P.map (aux_sym_3563 c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, mvpoly_lem_187 c t t' ht]

theorem mvpoly_alg_hom_eq_of_number_field_lem_2 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ) (f : Option φ) (v : aux_sym_3093 ζ δ) :
    aux_sym_3563 c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (aux_sym_2944 f v))) = algebraMap ℚ L (t' (aux_sym_2944 f v)) := by
  rw [eq_ratCast]; simp [aux_sym_3563]

theorem sum_eq_of_poly_ring_hom_lem {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem eval_eq_of_poly_ring_hom_lem_7 {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure AuxNs2220.RingHomStruct2 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : AuxNs2220 B η ζ)
    (χ : B →+* R) (𝒞' : AuxNs2220 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  aux_sym_5344 : ∀ i, (𝒞.aux_sym_5344 i).map χ = (𝒞'.aux_sym_5344 i).map χ'
  aux_sym_7331 : ∀ i, (𝒞.aux_sym_7331 i).map χ = (𝒞'.aux_sym_7331 i).map χ'
  aux_sym_5578 : ∀ i, (𝒞.aux_sym_5578 i).map χ = (𝒞'.aux_sym_5578 i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : AuxNs2220 B η ζ} {χ : B →+* R} {𝒞' : AuxNs2220 B' η ζ} {χ' : B' →+* R}

def AuxNs2220.AuxNs4126.auxDef_5739 (h : 𝒞.RingHomStruct2 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) : 𝒞.AuxNs4126 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  aux_sym_9828 := ⟨by rw [h.W]; exact S.aux_sym_9828.1, fun i => by rw [h.aux_sym_7331 i]; exact S.aux_sym_9828.2 i⟩
  aux_sym_5344 i a := (eval_eq_of_poly_ring_hom_lem_7 (h.aux_sym_5344 i) _).trans (S.aux_sym_5344 i a)

theorem AuxNs2220.AuxNs4126.aux_lem_1899 (h : 𝒞.RingHomStruct2 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) {k₂ : ℕ}
    (hS : S.AuxStruct27 k₂) : (S.auxDef_5739 h).AuxStruct27 k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [eval_eq_of_poly_ring_hom_lem_7 (h.θ i)] at hxy; exact hxy
  · rw [eval_eq_of_poly_ring_hom_lem_7 (h.e' i)]; exact h5 i σ
  · simp only [eval_eq_of_poly_ring_hom_lem_7 h.e]; exact aux_sym_10106

theorem AuxNs2220.AuxNs4126.aux_lem_16809 (h : 𝒞.RingHomStruct2 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) {T : aux_sym_2427 R η ζ A E}
    (hT : (S.auxDef_5739 h).AuxNs1035 T) : S.AuxNs1035 T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (eval_eq_of_poly_ring_hom_lem_7 (h.θ i) _)
  · exact (h4 i σ).2.1.trans (eval_eq_of_poly_ring_hom_lem_7 (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (eval_eq_of_poly_ring_hom_lem_7 (h.aux_sym_5578 i) _)
  · exact (h5 a).1.trans (eval_eq_of_poly_ring_hom_lem_7 h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (eval_eq_of_poly_ring_hom_lem_7 h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (eval_eq_of_poly_ring_hom_lem_7 (h.y j) _)
end

def polyCoeffDef_51 {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : aux_sym_3093 ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem aux_lem_20297 : auxDef_6944 := by
  intro h_step_55733 h_step_2070 h_step_44278 h_step_25451 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ h_step_18872
  obtain ⟨aux_sym_5370, hS⟩ := h_step_55733 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := h_step_2070 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + aux_sym_5370 + k), fun J c t L _ _ _ ϑ Ps w aux_sym_2202 h_step_4334 hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_step_16585, hfin, -⟩ := hS J c t L ϑ aux_sym_2202
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → aux_sym_7730 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.aux_sym_1878 c t ϑ g i := fun i => by
    rw [← S.aux_sym_5344 i a₀, hΘ]; exact alg_hom_eval_eq_of_mvpoly_lem_6 c t (𝒜.aux_sym_5344 g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_step_50624, h_step_17875, hq⟩ := hN L η ζ A E (aux_decl_542 𝒜 g c t) S a₀ (𝒜.aux_sym_6848 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) aux_sym_2202.field.1 hA hE
    aux_sym_2202.aux_sym_8590.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_step_24275, hyv, aux_sym_6080, h_step_36781⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_step_24275
      rw [hw' p]
      refine ⟨h_step_24275, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_step_36781 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (aux_sym_3563 c t)) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_of_number_field_mvpoly_lem, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.aux_sym_5578 g i).map (aux_sym_3563 c t)) /
          ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_of_number_field_mvpoly_lem, zpow_zero, map_one]; exact aux_sym_6080 i
      · rw [hx i]; exact (h_step_36781 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + aux_sym_5370 + k) : ℕ) : ℝ) * J := by
    have h_step_8232 := h_step_44278 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_step_4334
    rw [← sub_nonneg]
    have aux_sym_5952 := aux_sym_2202.size.1
    have h_step_7475 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_step_8232.trans h_step_16585) hsum) h_step_7475,
      mul_le_mul_of_nonneg_left aux_sym_5952 h_step_7475]
  refine ⟨polyCoeffDef_51 δ θ e' e vp β, fun v => ?_,
    fun h0 => h_step_17875.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_step_50624.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_step_50624.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_step_50624.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_step_50624.2.1.trans hH
      · exact h_step_50624.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (aux_sym_3563 c t)) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L) = 𝒜.aux_decl_460 c t ϑ g := by
      rw [hΘ]; exact aeval_of_number_field_mvpoly_lem c t (𝒜.be g) 𝒜.D ϑ
    have h_step_18509 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_step_18509
    rw [← hbv]; exact h_step_18509
  · have aux_sym_8921 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_step_50624.1 a ha).1
    have hSI : (mvpolyOptionSumDef_2 𝒜 δ (some g)).RingHomStruct2 (aux_sym_3563 c fun l => (t' l : L))
        ((aux_decl_542 𝒜 g c t).aux_sym_84 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvpoly_lem_187 c t t' ht) 𝒜.D
        vp := (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvpoly_alg_hom_eq_of_number_field_lem c t t' ht 𝒜.W
        be := mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.be g)
        e := sum_eq_of_poly_ring_hom_lem _ _ (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inr (.inl k)))))
          e (aux_sym_8921 e (by simp)) fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.y g j)
        aux_sym_5344 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_5344 g i)
        aux_sym_7331 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_7331 g i)
        aux_sym_5578 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_5578 g i)
        θ := fun i => sum_eq_of_poly_ring_hom_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (aux_sym_8921 _ (by simp))
          fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sum_eq_of_poly_ring_hom_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (aux_sym_8921 _ (by simp))
          fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_step_18872 L (aux_sym_3563 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.aux_sym_84 θ e' e vp β).auxDef_5739 hSI)
    have h_step_47401 := hgen (AuxNs2220.AuxNs4126.aux_lem_1899 hSI _ h_step_17875)
    have hχ : ∀ P, aux_sym_3563 c (fun l => (t' l : L)) P = ((aux_sym_3563 c t' P : ℚ) : L) := fun P => by
      rw [← alg_hom_eq_of_number_field_mvpoly_lem_2, eq_ratCast]
    have h_step_485 : aux_sym_3563 c t' D' ≠ 0 := fun h => h_step_47401 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_step_20527, h_step_1921, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_step_47401)
    refine ⟨h_step_485, fun p hp a => ?_⟩
    have h_step_23409 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (AuxNs2220.AuxNs4126.aux_lem_16809 hSI _ h_step_20527) h_step_1921 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_step_23409
    have hra : r a = ((aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_step_485)), mul_comm]
      exact h1
    rw [hra] at h_step_23409
    by_cases hx0 : aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_step_25451 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_step_23409

end aux_sym_5167.aux_sym_10678.Loc
