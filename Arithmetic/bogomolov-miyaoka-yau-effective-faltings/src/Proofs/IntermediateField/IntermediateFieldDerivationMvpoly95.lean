import Proofs.General.AuxLemmas744
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open Cone aux_sym_279 AuxNs3968 aux_sym_5167.AuxNs5459

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev algHomSubalgebraComplexDef_2 {R : Subalgebra ℚ K} (φ : aux_sym_7939 R) : R →ₐ[ℚ] ℂ := φ

private def aux_decl_105 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : aux_sym_7939 R') : R →+* ℂ :=
  ((algHomSubalgebraComplexDef_2 φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma aux_sym_6400 {R : Subalgebra ℚ K} (φ : aux_sym_7939 R) {a : K} (h : a ∈ R) : φ.val a = algHomSubalgebraComplexDef_2 φ ⟨a, h⟩ := by
  simp only [aux_sym_7939.val, h, ↓reduceDIte]

private lemma aux_lem_323 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : aux_sym_7939 R') (a : R) :
    aux_decl_105 hle φ a = φ.val (a : K) := by
  rw [aux_sym_6400 φ (hle a.2)]
  rfl

private lemma aux_lem_253 {R : Subalgebra ℚ K} (φ : aux_sym_7939 R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (algHomSubalgebraComplexDef_2 φ) e
  rw [map_mul, map_one, ← aux_sym_6400 φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma aux_lem_517 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : aux_sym_7939 R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => algHomSubalgebraComplexDef_2 φ (y p) := funext fun p => aux_sym_6400 φ (hx p)
  have aux_sym_1515 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [aux_sym_1515 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [aux_sym_1515, aux_sym_1515]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [aux_sym_6400 φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [aux_sym_1515])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (algHomSubalgebraComplexDef_2 φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma mvpoly_aeval_of_subalgebra_lem {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : aux_sym_7939 R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [aux_lem_517 x hx r s hs, aux_lem_517 x hx r s hs, funext h]

end Points

private lemma of_subalgebra_lem_12 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma aux_lem_13598 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {β β' : X → ℝ} (h : U.aux_sym_7037 β)
    (hle : U.Le β β') : U.aux_sym_7037 β' := by
  obtain ⟨k, hk, f, ⟨h_step_52819, aux_sym_6647, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨h_step_52819, aux_sym_6647, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma aux_sym_1705 {Q : System} (hQ : Q.AuxNs263) (c : ℕ) : 0 < Q.aux_sym_217 c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma aux_lem_5953 {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : aux_sym_126 R g n) (ρ : R →+* R')
    (q : AuxNs73 n) : (M.map ρ).aux_sym_201 q = ρ (M.aux_sym_201 q) := by
  rcases q with q | q <;> rfl

private lemma of_ring_hom_finset_lem (aux_sym_8186 : ringHomAlgHomDef_10) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : aux_sym_126 R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.AuxNs2025 S) (ρ : R →+* R') : (M.map ρ).AuxNs2025 S := by
  refine ⟨⟨BaseChange.of_ring_hom_lem_37 ρ h.1.1, fun j w hw => ?_, BaseChange.of_ring_hom_lem_84 ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((aux_sym_8186 R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma eq_of_subalgebra_finset_lem (aux_sym_8186 : ringHomAlgHomDef_10) (table : AuxNs77) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → AuxNs73 n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : AuxNs566 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.aux_decl_954 x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : aux_sym_126 R g n, M.AuxNs2025 S₀ ∧ M.aux_sym_201 ∘ co = x' := by
  obtain ⟨M, hM, h_step_388⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := aux_lem_5953 R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, h_step_7816, aux_sym_5060⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.aux_sym_201 (co p) = (M.aux_sym_201 ∘ co) p from rfl, h_step_388, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact of_ring_hom_finset_lem aux_sym_8186 hg h_step_7816 e
  · have := congrArg (fun E : aux_sym_126 K g n => E.aux_sym_201 (co p)) aux_sym_5060
    simp only [eq_of_ring_hom_lem_424] at this
    rw [show M.aux_sym_201 (co p) = (M.aux_sym_201 ∘ co) p from rfl, h_step_388, ← hx' p] at this
    rw [Function.comp_apply, eq_of_ring_hom_lem_424]
    exact this

section derivationSubalgebraComplexDef_4
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : aux_sym_2191 (aux_sym_7939 R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma aux_lt_lem_788 (φ : aux_sym_7939 R) {len : ℕ} (v : Fin len → K) (aux_sym_6589 : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (aux_sym_8036 : ∃ l, v l ≠ 0) : 0 < aux_sym_1914 (φ.aux_sym_317 v) := by
  obtain ⟨l, hl⟩ := aux_sym_8036
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (aux_lem_253 φ hl (aux_sym_6589 l).1 (aux_sym_6589 l).2)) 2⟩

private lemma aux_lem_32830 (hU : DerivationStruct U ξ D) (P : AuxNs28 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (aux_sym_8036 : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.AuxNs670 (P.aux_decl_202 i) :=
  ⟨P.len, fun l => aux_sym_7939.val (P.w i l), fun l => hU.aux_sym_11016 _ (hw i l).1,
    fun φ _ => ⟨aux_lt_lem_788 φ (P.w i) (hw i) (aux_sym_8036 i), rfl⟩⟩

private lemma aux_lem_27658 (hU : DerivationStruct U ξ D) (P : AuxNs28 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (aux_sym_8036 : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, AuxNs4911 ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.aux_sym_5639 (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := aux_lt_lem_788 φ (P.w 2) (hw 2) (aux_sym_8036 2)
  have h3 := aux_lt_lem_788 φ (P.w 3) (hw 3) (aux_sym_8036 3)
  have hle : aux_sym_1914 (φ.aux_sym_317 (P.w 3)) ≤ (∑ l, B l) * aux_sym_1914 (φ.aux_sym_317 (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, AuxNs28.θ, Pi.sub_apply, AuxNs28.aux_decl_202]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end derivationSubalgebraComplexDef_4

private lemma aux_sym_290 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  unfold aux_sym_7939.val
  split_ifs
  · exact map_zero (algHomSubalgebraComplexDef_2 φ)
  · rfl

private lemma aux_lem_531 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [aux_sym_7939.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (algHomSubalgebraComplexDef_2 φ) ⟨a, ha⟩ k

private lemma of_ring_hom_lem_89 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → AuxNs73 n}
    {cell : Fin Q.r → Finset ℕ} (hD : AuxNs566 g n S₀ Q co cell) {R : Type} [CommRing R] {M : aux_sym_126 R g n}
    (hM : M.AuxNs2025 S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (aux_sym_2202 : Q.aux_decl_954 (ρ ∘ M.aux_sym_201 ∘ co)) : (M.map ρ).AuxNs2807 := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := aux_sym_2202.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.aux_sym_201 ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.aux_sym_201 ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.aux_sym_201 ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma log_le_of_subalgebra_finset_lem {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → AuxNs73 n}
    {cell : Fin Q.r → Finset ℕ} (hD : AuxNs566 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : aux_sym_126 R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.aux_sym_201 (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (aux_sym_6589 : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (h_step_51284 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (aux_sym_8036 : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : aux_sym_7939 R', Real.log (aux_sym_1914 (φ.aux_sym_317 v)) ≤ Real.log (M.map (aux_decl_105 hle φ)).aux_sym_127 + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (aux_sym_8337 g n).filter (fun q => 0 < q.aux_sym_257),
      0 ≤ ‖(M.map (aux_decl_105 hle φ)).aux_sym_201 q‖ ^ (2 * (small g / q.aux_sym_257.toNat)) := fun _ _ => by positivity
  have h_step_12338 : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (aux_decl_105 hle φ)).aux_sym_127 := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, aux_sym_290, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := aux_sym_6589 ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (aux_sym_8337 g n).filter (fun q => 0 < q.aux_sym_257) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (aux_sym_8337 g n : Set (AuxNs73 n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (aux_decl_105 hle φ)).aux_sym_201 (co p) = φ.val (x p) := by
      rw [eq_of_ring_hom_lem_424, ← hC p, ← aux_lem_323 hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.aux_sym_201 (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [aux_lem_531 φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.aux_sym_9480.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := aux_sym_8036
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := aux_lem_253 φ hl₀ (h_step_51284 l₀).1 (h_step_51284 l₀).2
    positivity
  have h_step_36865 : aux_sym_1914 (φ.aux_sym_317 v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have h_step_22516 : ‖φ.val (v l₀)‖ ^ 2 ≤ aux_sym_1914 (φ.aux_sym_317 v) := by
    rw [h_step_36865]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have h_step_22545 : aux_sym_1914 (φ.aux_sym_317 v) ≤ len * (M.map (aux_decl_105 hle φ)).aux_sym_127 := by
    rw [h_step_36865]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (aux_decl_105 hle φ)).aux_sym_127 :=
          Finset.sum_le_sum fun l _ => h_step_12338 l
      _ = len * (M.map (aux_decl_105 hle φ)).aux_sym_127 := by simp
  have hM : 0 < (M.map (aux_decl_105 hle φ)).aux_sym_127 := lt_of_lt_of_le hpos (h_step_12338 l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos h_step_22516) h_step_22545

theorem aux_lem_20112 : auxDef_10482 := by
  intro aux_sym_5141 aux_sym_8186 table h_step_19314 aux_sym_724 aux_sym_10093 aux_sym_8097 aux_sym_5056 g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.AuxNs263 := h_step_19314 g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, h_step_40488, hx', h_step_27530, h_step_18870⟩ := aux_sym_724 Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, h_step_25283⟩ := eq_of_subalgebra_finset_lem aux_sym_8186 table hg hD x hx R x' hx'
  have hm := aux_sym_1705 hQ c
  let P : AuxNs28 K := ⟨len, fun i l => (w i l : K), Q.aux_sym_217 c⟩
  have hRK := h_step_27530 K R.val.toRingHom
  have aux_sym_8036 : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, AuxNs4911 ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, h_step_18870, fun O _ => ?_⟩
  swap
  · have h_step_18731 := ((h_step_27530 L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at h_step_18731
    exact ⟨fun a ha => (h_step_18731.1 a).1 ha, fun hg => h_step_18731.2.1 hg⟩
  classical
  have hu := aux_lem_5953 R g
  have : Countable R := of_subalgebra_lem_12 h_step_40488
  have h_step_37064 : AuxNs1591 Q (M.aux_sym_201 ∘ co) w (Q.aux_sym_217 c) := h_step_25283 ▸ h_step_27530
  have hsmooth : M.auxDef_101 := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (of_ring_hom_lem_89 hD hMf hu ρ (h_step_37064 L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (of_ring_hom_lem_89 hD hMf hu ρ (h_step_37064 _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, aux_sym_8602, h_step_5677⟩ := aux_sym_8097 g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := h_step_40488
  refine ⟨hm, aux_sym_8036, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.aux_sym_7037.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR h_step_25227 => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have aux_sym_1515 : ∀ a : R, (fun φ => aux_decl_105 hle φ a) = aux_sym_7939.val (a : K) :=
    fun a => funext fun φ => aux_lem_323 hle φ a
  have aux_sym_3024 : ∀ a : R, U.AuxNs3221 fun φ => aux_decl_105 hle φ a := fun a => by
    rw [aux_sym_1515]; exact hU.aux_sym_11016 _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have h_step_21725 := aux_sym_10093 g n S₀ Q co cell hg hD R M len (Q.aux_sym_217 c) k w (aux_sym_7939 R') U (aux_decl_105 hle) hMf hm
    h_step_37064 hU.aux_sym_645.1 aux_sym_3024
  have hwt : ∀ i, aux_sym_257 (aux_decl_105 hle) (w i) = P.aux_decl_202 i := fun i => funext fun φ => by
    simp only [aux_sym_257, AuxNs28.aux_decl_202, aux_lem_323]
    rfl
  have hψ : ((Q.aux_sym_217 c : ℝ)⁻¹ • (aux_sym_257 (aux_decl_105 hle) (w 0) - aux_sym_257 (aux_decl_105 hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : aux_sym_257 (aux_decl_105 hle) (w 2) - aux_sym_257 (aux_decl_105 hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at h_step_21725
  have hcont : ∀ a : R, Continuous fun φ => aux_decl_105 hle φ a := fun a => by
    rw [aux_sym_1515]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : aux_sym_7939 R') (s : K) => φ.val s))
  have hh : ∀ φ, aux_decl_105 hle φ h ≠ 0 := fun φ => by
    rw [aux_lem_323]
    exact aux_lem_253 φ (fun h' => aux_sym_8602 (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, h_step_47203, aux_sym_6395⟩ := h_step_5677 k (aux_sym_7939 R') U (aux_decl_105 hle) P.ψ P.θ hcont hh hU.aux_sym_645 aux_sym_3024 h_step_21725
  have h_step_13876 : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := h_step_25227
  have h_step_31574 := aux_lem_32830 hU P h_step_13876 aux_sym_8036
  have h_step_14549 : U.AuxNs627 P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (h_step_31574 0)) (Submodule.subset_span (h_step_31574 1)))
  have h_step_51155 : U.AuxNs627 P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (h_step_31574 2)) (Submodule.subset_span (h_step_31574 3))
  have aux_sym_4336 : ∀ φ, (M.map (aux_decl_105 hle φ)).AuxNs2025 S₀ ∧ IsIntegrallyClosed (M.map (aux_decl_105 hle φ)).ring :=
    fun φ => ⟨of_ring_hom_finset_lem aux_sym_8186 hg hMf _, (of_ring_hom_lem_89 hD hMf hu _ (h_step_37064 ℂ (aux_decl_105 hle φ)).1).1⟩
  have h_step_36023 : ∀ q, U.AuxNs3221 fun φ => (M.map (aux_decl_105 hle φ)).aux_sym_201 q := fun q => by
    simp only [eq_of_ring_hom_lem_424]; exact aux_sym_3024 (M.aux_sym_201 q)
  refine ⟨⟨A, h_step_47203, aux_sym_6395⟩, ?_, ?_⟩
  · intro Y _ V ι hV h_step_47313 h_step_41127 h_step_12584 h_step_34871
    have hb := aux_sym_5141.bounded k (aux_sym_7939 R') Y U V ι A P.ψ P.θ hU.aux_sym_645.1 hV.1 h_step_47313 h_step_41127 h_step_12584 h_step_14549 h_step_51155
      (aux_lem_27658 hU P h_step_13876 aux_sym_8036 hdom) h_step_47203 aux_sym_6395 h_step_34871
    have h_step_38998 := (aux_sym_5141.aux_sym_5318 k (aux_sym_7939 R') U hU.aux_sym_645.1).2 1 Y V ι hV.1 h_step_47313 h_step_41127 h_step_12584
    obtain ⟨E, hE⟩ := (aux_sym_5056 g n 1 S₀ Y V (fun y => M.map (aux_decl_105 hle (ι y))) (P.ψ ∘ ι) hg hV
      (h_step_38998.2.2.2 _ h_step_14549) (fun q => h_step_38998.2.1 _ (h_step_36023 q)) (fun y _ => aux_sym_4336 (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_step_26621, -⟩ := (h_step_21725 (ι ∘ σ) (h_step_38998.1 σ hσ)).1
        exact ⟨N, e, C', hC', h_step_26621⟩)).2 rfl hb.1 hb.2
    have h_step_11321 : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have h_step_8983 : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.aux_sym_201 (co p) := fun y hy p => by
      rw [← hE y hy, eq_of_ring_hom_lem_424, aux_lem_323, ← hx' p, ← h_step_25283]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [aux_sym_7939.aux_sym_317, hrs]
      exact mvpoly_aeval_of_subalgebra_lem x h_step_11321 (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [h_step_8983 y hy, h_step_8983 y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (aux_sym_5056 g n k S₀ (aux_sym_7939 R') U (fun φ => M.map (aux_decl_105 hle φ)) P.ψ hg hU.aux_sym_645 h_step_14549 h_step_36023
      (fun φ _ => aux_sym_4336 φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_step_26621, -⟩ := (h_step_21725 σ hσ).1
        exact ⟨N, e, C', hC', h_step_26621⟩)).1 ε hε
    obtain ⟨B, hB⟩ := log_le_of_subalgebra_finset_lem hD hle M x (fun p => by rw [← hx' p, ← h_step_25283]; rfl) (P.w 4) h_step_18870 (h_step_13876 4)
      (aux_sym_8036 4)
    refine aux_lem_13598 hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.aux_sym_9480.2, AuxNs28.aux_decl_202]
    push_cast
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
