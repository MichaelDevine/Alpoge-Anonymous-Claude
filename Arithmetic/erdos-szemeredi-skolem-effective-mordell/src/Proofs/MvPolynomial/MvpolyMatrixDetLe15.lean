module
public import Proofs.Derivation.DerivationMvpolyMatrix29
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

namespace MvpolyMatrixNs6

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem aux_lem_19711 [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (h_step_32556 : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using h_step_32556
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem mem_of_ideal_lem_16 {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem ideal_mem_of_mvpoly_option_lem {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have aux_sym_9549 : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) aux_sym_9549
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have aux_sym_5952 : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ aux_sym_5952

private theorem mvpoly_lem_265 {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem mvpoly_matrix_exists_lem {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have aux_sym_8036 : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (mvpoly_lem_265 (hq (τ i)) (v i)).2 (aux_sym_8036 i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (mvpoly_lem_265 (hq (τ i)) (v i)).1

private def mvpolyCoeffFinsuppDef_4 [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem mvpoly_le_lem_291 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem coeff_le_of_mvpoly_lem_32 {d : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem aux_lem_19393 [Fintype σ] (d : ℕ) : Set.InjOn (mvpolyCoeffFinsuppDef_4 (σ := σ) d) {p | aux_sym_388 d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases h_step_23904 : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (h_step_23904 i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (h_step_23904 i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [mvpolyCoeffFinsuppDef_4, hm, Fin.mk.injEq] at h
    have h1 := coeff_le_of_mvpoly_lem_32 hp m
    have h2 := coeff_le_of_mvpoly_lem_32 hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at h_step_23904
    obtain ⟨i, hi⟩ := h_step_23904
    have hz : ∀ r : MvPolynomial σ ℤ, aux_sym_388 d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := mvpoly_le_lem_291 (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem aux_le_lem_4127 (hG : aux_sym_8606 G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem aux_le_lem_6513 (hG : aux_sym_8606 G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_le_lem_4127 hG le_rfl))

private theorem aux_le_lem_10260 (hG : aux_sym_8606 G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (aux_le_lem_4127 hG le_rfl))

private theorem aux_le_lem_7123 (hG : aux_sym_8606 G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (aux_le_lem_4127 hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact aux_le_lem_10260 hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem aux_le_lem_4943 (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem aux_le_lem_5833 (hG : aux_sym_8606 G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine aux_le_lem_10260 hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem aux_sym_6714 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : aux_sym_388 g p) : aux_sym_388 g' p := (aux_lem_31905 σ σ g g' p p).1 h hp
private theorem aux_lem_16499 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) : aux_sym_388 g (-p) := (aux_lem_31905 σ σ g g p p).2.2.2.2.1 hp
private theorem aux_lem_33424 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 g q) : aux_sym_388 (g + 1) (p + q) :=
  (aux_lem_31905 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem aux_lem_8754 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 g' q) : aux_sym_388 (g + g') (p * q) :=
  (aux_lem_31905 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i
private theorem mvpoly_lem_66 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m hm
private theorem mvpoly_lem_307 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (i : σ) : aux_sym_388 (2 * g) (pderiv i p) :=
  (aux_lem_31905 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem aux_sym_10023 {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : aux_sym_388 g p) : aux_sym_388 g (rename f p) :=
  (aux_lem_31905 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem det_of_mvpoly_matrix_lem_9 {g : ℕ} [Fintype τ] [DecidableEq τ] (aux_sym_9930 : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, aux_sym_388 g (aux_sym_9930 i j)) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) aux_sym_9930.det :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 aux_sym_9930 h


end MvpolyMatrixNs6

open MvpolyMatrixNs6

variable {g M : ℕ}
theorem mvpoly_matrix_le_of_alg_hom_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B A S : ℕ} (hP : AuxNs2734 P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (h_step_109 : G^[3] A ≤ S)
    (h_step_52168 : auxDef_2144 g M)
    (f : Fin B → MvPolynomial P.AuxNs73 ℤ)
    (hf : ∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.aux_sym_257 e)
    (h_step_32556 : ∀ F ∈ P.aux_decl_323, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (h_step_39649 : ∀ f, aux_sym_388 B (W f)) (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    (h_step_46571 : ∀ E, aux_sym_388 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n))
    (h_step_24646 : ∀ k, aux_sym_388 B (ch k))
    (h_step_21476 : ∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g))
    (h_step_39816 : ∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2))
    (h_step_54433 : ∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g))
 :
    ∃ (m : ℕ) (aux_sym_7565 : Fin m → Fin r × Frame g M × (Fin g → aux_sym_10374 g M))
      (eqn : ∀ α, finsetDef_56 P (aux_sym_7565 α).2.1 → MvPolynomial P.AuxNs73 ℤ) (Δ : Fin m → MvPolynomial P.AuxNs73 ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.aux_decl_323) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.aux_sym_257 e) ∧
      (∀ α, (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.aux_decl_323, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (aux_sym_7565 α).2.1 ∉ P.aux_decl_323 ∧ D (aux_sym_7565 α).2.2 ∉ P.aux_decl_323 ∧
        C (A ! : ℤ) * (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.AuxNs73 ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ aux_sym_388 S Δ' ∧
        (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have h_step_34434 : 3 ≤ B := by have := hP.level; have := h_step_52168.1; have := h_step_52168.2.1; omega
  have hIs : Fintype.card P.AuxNs73 ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.AuxNs73 ≤ B := hIs.trans hsB
  have h_step_30259 : Fintype.card (aux_sym_10374 g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have aux_sym_6565 : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.aux_sym_3857 h le_rfl
  have h_step_46603 : B ≤ A := (aux_sym_6565 (Nat.zero_le 7)).trans hBA
  have h_step_43678 : A ≤ S := (hG.aux_sym_582 3 A).trans h_step_109
  have h_step_15302 : G^[7] B ≤ S := hBA.trans h_step_43678
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.aux_decl_323, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := aux_lem_19711 P.aux_decl_323 f (B !) h_step_32556
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial h_step_46603
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have h_step_43363 : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have h_step_21832 : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have h_step_21605 : ∀ k, rep (rep k) = rep k := fun k => h_step_21832 _ _ (h_step_43363 k)
  let minor : ∀ fr : Frame g M, (finsetDef_56 P fr → Fin B) → MvPolynomial P.AuxNs73 ℤ := fun fr aux_sym_10991 =>
    (Matrix.of fun i j : finsetDef_56 P fr => pderiv (j : P.AuxNs73) (f (aux_sym_10991 i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → aux_sym_10374 g M),
      (finsetDef_56 P t.2.1 → Fin B) × MvPolynomial P.AuxNs73 ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.aux_decl_323 ∧ D x.1.2.2 ∉ P.aux_decl_323 ∧ aux_sym_388 (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.aux_sym_257 e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.AuxNs73 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → aux_sym_10374 g M) ×
    (P.AuxNs73 → Option (Fin B)) × ((P.AuxNs73 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (mvpolyCoeffFinsuppDef_4 B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ finsetDef_56 P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, mvpolyCoeffFinsuppDef_4 (G^[2] B) x.1.2.2)
  have h_step_14687 : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, aux_sym_10991, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, h_step_3170, h'⟩, hx'⟩ he
    have aux_sym_7719 : (mvpolyCoeffFinsuppDef_4 B (ch k), fr, E, _, mvpolyCoeffFinsuppDef_4 (G^[2] B) h) = (mvpolyCoeffFinsuppDef_4 B (ch k'), fr', E', _, mvpolyCoeffFinsuppDef_4 (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at aux_sym_7719
    obtain ⟨h1, h2, h3, h4, h5⟩ := aux_sym_7719
    subst h2 h3
    have hk : ch k = ch k' := aux_lem_19393 B (h_step_24646 k) (h_step_24646 k') h1
    have h_step_3248 : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := h_step_21832 _ _    hk
      _ = k' := hx'.1
    subst h_step_3248
    have hh : h = h' := aux_lem_19393 _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : aux_sym_10991 = h_step_3170 := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let aux_sym_7635 : Fintype ((P.AuxNs73 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let aux_sym_4725 : Fintype (Frame g M) := inferInstance
  let aux_sym_5959 : Fintype (Fin g → aux_sym_10374 g M) := inferInstance
  let aux_sym_6145 : Fintype (P.AuxNs73 → Option (Fin B)) := inferInstance
  let aux_sym_8537 : Fintype ((P.AuxNs73 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc h_step_14687
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have h_step_31342 : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.aux_le_lem_4309 B).trans (aux_sym_6565 (by norm_num)))
  have h_step_16681 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (aux_sym_6565 (i := 1) (by norm_num))
  have h_step_14894 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (aux_sym_6565 (i := 2) (by norm_num))
  have h_step_15713 : Nat.card P.AuxNs73 = Fintype.card P.AuxNs73 := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.AuxNs73 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_step_15713]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h_step_14894 (aux_le_lem_7123 hG hIB)
  have aux_sym_514 : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (auxDef_8359 g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := aux_sym_10374 g M),
      Nat.card_eq_fintype_card (α := auxDef_8359 g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := aux_le_lem_6513 hG (by nlinarith)
    refine h_step_14894 ((aux_le_lem_10260 hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → aux_sym_10374 g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := aux_sym_10374 g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact h_step_16681 (aux_le_lem_10260 hG (by omega) (by omega) le_rfl)
  have h_step_8279 : Nat.card (P.AuxNs73 → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, h_step_15713, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact h_step_16681 (aux_le_lem_10260 hG (by omega) (by omega) le_rfl)
  have h_step_21260 : Nat.card ((P.AuxNs73 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_step_15713]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact aux_le_lem_7123 hG (hIB.trans (aux_sym_6565 (Nat.zero_le 2)))
  have h_step_21979 : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc h_step_14687).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact aux_le_lem_5833 hG h_step_31342 hc1 aux_sym_514 hc3 h_step_8279 h_step_21260
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let aux_sym_7565 : Fin m → Fin r × Frame g M × (Fin g → aux_sym_10374 g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, finsetDef_56 P (aux_sym_7565 α).2.1 → MvPolynomial P.AuxNs73 ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.AuxNs73 ℤ := fun α => ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1 *
    minor (aux_sym_7565 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.AuxNs73 ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.AuxNs73 ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have h_step_40400 : ∀ α, aux_sym_388 (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (finsetDef_56 P (aux_sym_7565 α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have aux_sym_2099 := det_of_mvpoly_matrix_lem_9 (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 =>
      pderiv (j : P.AuxNs73) (f ((eq.symm α).1.2.1 i))) fun i j => mvpoly_lem_307 (hf _).2.1 _
    have h1 := aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (h_step_24646 (aux_sym_7565 α).1) (h_step_46571 (aux_sym_7565 α).2.2))
      (h_step_39649 (aux_sym_7565 α).2.1)) aux_sym_2099) (eq.symm α).2.2.2.2.1
    refine aux_sym_6714 ?_ h1
    have h_step_41736 : B + B + B + Fintype.card (finsetDef_56 P (aux_sym_7565 α).2.1) *
        (2 * B + Fintype.card (finsetDef_56 P (aux_sym_7565 α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.aux_sym_117 B).le)
      refine aux_le_lem_10260 hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := aux_le_lem_6513 hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right h_step_41736 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := aux_sym_6565 (by norm_num)
  refine ⟨m, aux_sym_7565, eqn, Δ, h_step_21979.trans ((aux_sym_6565 (by norm_num)).trans h_step_15302), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨aux_sym_8600, h_step_47748⟩ := (eq.symm α).2.2.2.2.2.1
    choose aux_sym_2110 hef using fun j => (hf j).2.2
    obtain ⟨aux_sym_3558, hdm⟩ := mvpoly_matrix_exists_lem (w := P.aux_sym_257)
      (fun j : finsetDef_56 P (aux_sym_7565 α).2.1 => (j : P.AuxNs73)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => aux_sym_2110 ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + auxDef_4242 g + aux_sym_3558 + aux_sym_8600), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((h_step_54433 _).mul (h_step_39816 _)).mul (h_step_21476 _)).mul hdm |>.mul h_step_47748)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1 *
        minor (aux_sym_7565 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (aux_sym_7565 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.AuxNs73 ℤ := Sum.elim f Δ'
    let aux_sym_1963 : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.AuxNs73) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have aux_sym_10106 : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have h_step_29065 : B ≤ G^[6] B := aux_sym_6565 (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.AuxNs73) ℤ) ∈ Ideal.span (Set.range aux_sym_1963) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.AuxNs73) (Option (Fin B ⊕ Fin m)) aux_sym_1963 ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have aux_sym_4132 : B ≤ G^[5] B := aux_sym_6565 (Nat.zero_le 5)
        rw [← aux_sym_10106]
        refine aux_le_lem_6513 hG (le_trans ?_ (aux_le_lem_4943 _))
        omega
      · intro o
        cases o with
        | none =>
          have aux_sym_1520 : aux_sym_388 (B + B + B) u := aux_lem_8754 (aux_lem_8754 (h_step_24646 k) (h_step_46571 E)) (h_step_39649 fr)
          have h1 := aux_lem_8754 (mvpoly_lem_226 (none : Option P.AuxNs73)) (aux_sym_10023 some aux_sym_1520)
          have h2 : aux_sym_388 (1 + (B + B + B)) (1 : MvPolynomial (Option P.AuxNs73) ℤ) := by
            rw [← C_1]; exact mvpoly_lem_66 1 (by simp [Nat.one_le_two_pow])
          have h3 := aux_lem_33424 h2 (aux_lem_16499 h1)
          show aux_sym_388 _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := aux_le_lem_6513 hG (by have := aux_le_lem_4943 B; omega)
          exact aux_sym_6714 (hB1.trans (aux_sym_6565 (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact aux_sym_10023 some (aux_sym_6714 h_step_29065 (hf j).2.1)
          | inr α => exact aux_sym_10023 some (aux_sym_6714 (aux_sym_6565 (by norm_num)) (h_step_40400 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.AuxNs73 → ℂ := fun i => x (some i)
        have h_step_55918 : ∀ p : MvPolynomial P.AuxNs73 ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.aux_decl_323, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := h_step_32556 F hF
          have aux_sym_5181 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [aux_sym_1963, Option.elim, q, Sum.elim_inl, h_step_55918] at this
            exact this
          have h1 := aux_sym_5181 ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have aux_sym_8036 : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (aux_sym_1963 none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [aux_sym_1963, Option.elim, map_sub, map_one, map_mul, aeval_X, h_step_55918, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', aux_sym_10991, h, hW', hD', hne', hb, hhom, h_step_26873, aux_sym_2099⟩ := mvpoly_matrix_ne_zero_of_alg_hom_lem_2 hG hT hP hsB
          h_step_52168 f hf h_step_32556 hc W hW h_step_39649 D hD h_step_46571 ch hch h_step_24646 h_step_21476 h_step_39816 h_step_54433 x' hx' aux_sym_8036
        let y : Idx := ⟨⟨(rep k', fr', E'), aux_sym_10991, h⟩, h_step_21605 k', hW', hD', hb, hhom, h_step_26873⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [aux_sym_1963, Option.elim, q, Sum.elim_inr, h_step_55918] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have aux_sym_1515 : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' aux_sym_10991 * h := by
          simp only [Δ', aux_sym_7565]
          rw [hy]
        rw [aux_sym_1515, h_step_43363] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' aux_sym_10991 * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' aux_sym_10991) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' aux_sym_2099 hz
    have h_step_3470 := ideal_mem_of_mvpoly_option_lem q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.aux_decl_323 ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.AuxNs73 ℤ)
          (C (n : ℤ) : MvPolynomial P.AuxNs73 ℤ)) (P.aux_decl_323 ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := mem_of_ideal_lem_16 hJK h_step_3470
    obtain ⟨q0, aux_sym_2439⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [aux_sym_2439]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial h_step_43678) _⟩, rfl,
      aux_sym_6714 ((aux_sym_6565 (by norm_num)).trans h_step_15302) (h_step_40400 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1 *
        minor (aux_sym_7565 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end aux_sym_5167.aux_sym_6953.AuxNs5683
