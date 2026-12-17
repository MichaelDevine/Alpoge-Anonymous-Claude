import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs2486

theorem aux_sym_268 {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set aux_sym_5270 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ aux_sym_5270
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have aux_sym_6142 : Cardinal.mk aux_sym_5270 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans aux_sym_6142).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → aux_sym_5270))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R aux_sym_5270 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R aux_sym_5270 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := aux_sym_5270) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {aux_sym_5270 K : Type} [Field aux_sym_5270] [Field K] (σ : aux_sym_5270 →+* K) (t y : K) : aux_sym_5270[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def aux_sym_8606 {aux_sym_5270 K : Type} [Field aux_sym_5270] [Field K] (σ : aux_sym_5270 →+* K) (t y : K) (aux_sym_1305 : aux_sym_5270[X]) : Prop :=
  y ^ 2 = aux_sym_1305.eval₂ σ t ∧ ∀ A B : aux_sym_5270[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem poly_le_lem_8 {aux_sym_5270 : Type} [Field aux_sym_5270] (aux_sym_1305 : aux_sym_5270[X]) (G : aux_sym_5270[X][X]) :
    (G %ₘ (X ^ 2 - C aux_sym_1305)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C aux_sym_1305 : aux_sym_5270[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C aux_sym_1305 : aux_sym_5270[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem aux_sym_4299 {aux_sym_5270 K : Type} [Field aux_sym_5270] [Field K] {σ : aux_sym_5270 →+* K} {t y : K} {aux_sym_1305 : aux_sym_5270[X]}
    (hy : y ^ 2 = aux_sym_1305.eval₂ σ t) (G : aux_sym_5270[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C aux_sym_1305)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C aux_sym_1305)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C aux_sym_1305 : aux_sym_5270[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C aux_sym_1305) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C aux_sym_1305)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C aux_sym_1305)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (poly_le_lem_8 aux_sym_1305 G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem iff_of_poly_ring_hom_lem_2 {aux_sym_5270 K : Type} [Field aux_sym_5270] [Field K] {σ : aux_sym_5270 →+* K} {t y : K} {aux_sym_1305 : aux_sym_5270[X]}
    (h : aux_sym_8606 σ t y aux_sym_1305) (G : aux_sym_5270[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C aux_sym_1305) = 0 := by
  rw [aux_sym_4299 h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (poly_le_lem_8 aux_sym_1305 G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem aux_sym_1626 {aux_sym_5270 K K' : Type} [Field aux_sym_5270] [Field K] [Field K'] {σ : aux_sym_5270 →+* K} {t y : K}
    {σ' : aux_sym_5270 →+* K'} {t' y' : K'} {aux_sym_1305 : aux_sym_5270[X]} (h : aux_sym_8606 σ t y aux_sym_1305) (h' : aux_sym_8606 σ' t' y' aux_sym_1305)
    (G : aux_sym_5270[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [iff_of_poly_ring_hom_lem_2 h, iff_of_poly_ring_hom_lem_2 h']

theorem aux_lem_150 {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : AuxNs899.AuxNs284 f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, h_step_40749, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← h_step_40749]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem aux_sym_6136 {aux_sym_5270 k K : Type} [Field aux_sym_5270] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : AuxNs899.AuxNs284 f t y) (φ : aux_sym_5270 →+* k) (aux_sym_1305 : aux_sym_5270[X]) (hf : aux_sym_1305.map φ = f) :
    aux_sym_8606 ((algebraMap k K).comp φ) t y aux_sym_1305 := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := aux_lem_150 h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem aux_lem_7174 {aux_sym_5270 k K : Type} [Field aux_sym_5270] [Field k] [Field K] (τ : k →+* K) (φ : aux_sym_5270 →+* k)
    (t y : K) (G : aux_sym_5270[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem aux_eq_lem_989 {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    auxDef_523 (fun i => g (u i)) = g (auxDef_523 u) := by
  simp only [auxDef_523, aux_sym_3862, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem aux_eq_lem_10527 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    auxDef_523 (fun i => c * u i) = c ^ 8 * auxDef_523 u := by
  simp only [auxDef_523, aux_sym_3862]
  ring

theorem aux_sym_226 {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (AuxNs2755 k a → AuxNs2755 k b) ∧ ((auxDef_210 fun i => a i ^ N) → auxDef_210 fun i => b i ^ N) ∧
      ((auxDef_13978 fun i => b i ^ N) → auxDef_13978 fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ aux_sym_71 j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ aux_sym_71 j) i := by
      ext i
      simp [hp]
    rw [this, aux_eq_lem_10527, h, mul_zero]

theorem transfer {aux_sym_5270 k L L' R : Type} [Field aux_sym_5270] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra aux_sym_5270 R] (φ : R →+* L) (ψ : R →+* L') (σ : aux_sym_5270 →+* k)
    (e : aux_sym_5270 →+* ℂ) (hφ : ∀ c, φ (algebraMap aux_sym_5270 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap aux_sym_5270 R c) = algebraMap ℂ L' (e c))
    (aux_sym_5181 : ∀ r, φ r = 0 ↔ ψ r = 0)
    (aux_sym_8385 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : AuxNs699 ℂ L') (hg : aux_sym_2928 ℂ L' ≤ 1) (hP : auxDef_1210 ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : AuxNs2755 k fun i => φ (α i)) (hp : auxDef_210 fun i => φ (α i) ^ N) :
    auxDef_13978 fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, aux_sym_5181, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : auxDef_210 fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (aux_sym_5181 _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (aux_sym_5181 _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (aux_sym_5181 _).2 this
  have hm' : AuxNs2755 ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := aux_sym_8385 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap aux_sym_5270 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), auxDef_523 ((fun i => g (α i) ^ N) ∘ aux_sym_71 j) =
      g (auxDef_523 ((fun i => α i ^ N) ∘ aux_sym_71 j)) := by
    intro S _ g
    rw [← aux_eq_lem_989]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (aux_sym_5181 _).2 hj

theorem aux_decl_4 {aux_sym_5270 : Type} [Field aux_sym_5270] (e : aux_sym_5270 →+* ℂ) (P Q : aux_sym_5270[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem aux_sym_378 {aux_sym_5270 L' : Type} [Field aux_sym_5270] [Field L'] [Algebra ℂ L'] (e : aux_sym_5270 →+* ℂ) (aux_sym_1305 : aux_sym_5270[X])
    {t' y' : L'} (hD : AuxNs899.AuxNs284 (aux_sym_1305.map e) t' y') (r s : aux_sym_5270[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = aux_sym_1305.eval₂ ((algebraMap ℂ L').comp e) t' := (aux_sym_6136 hD e aux_sym_1305 rfl).1
  rw [aux_sym_4299 hy] at h hs
  rw [aux_sym_4299 hy] at h
  generalize (r %ₘ (X ^ 2 - C aux_sym_1305)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C aux_sym_1305)).coeff 1 = aux_sym_10729 at h
  generalize (s %ₘ (X ^ 2 - C aux_sym_1305)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C aux_sym_1305)).coeff 1 = aux_sym_7296 at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := aux_lem_150 hD (A1.map e - C c * A2.map e) (aux_sym_10729.map e - C c * aux_sym_7296.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : aux_sym_7296 ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact aux_decl_4 e aux_sym_10729 aux_sym_7296 c hB (sub_eq_zero.1 this.2)
  · exact aux_decl_4 e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem complex_le_of_poly_ring_hom_lem {aux_sym_5270 : Type} [Field aux_sym_5270] (e : aux_sym_5270 →+* ℂ) (aux_sym_1305 : aux_sym_5270[X]) (hsq : Squarefree (aux_sym_1305.map e))
    (aux_sym_8921 : (aux_sym_1305.map e).natDegree = 3) (h_step_26561 : AuxNs1254) (h_step_46992 : aux_sym_280) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), AuxNs699 ℂ L' ∧
      aux_sym_2928 ℂ L' ≤ 1 ∧ AuxNs899.AuxNs284 (aux_sym_1305.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := h_step_46992 ℂ (aux_sym_1305.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [h_step_26561 ℂ L' (aux_sym_1305.map e) t' y' hsq (by omega) hD, aux_sym_8921]

theorem aux_decl_76 {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem aux_lem_2037 {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : AuxNs899.AuxNs284 f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := aux_decl_76 t y r hr
  obtain ⟨D, rfl⟩ := aux_decl_76 t y s hs
  exact ⟨G, D, rfl⟩

theorem aux_decl_428 {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem poly_eq_of_subfield_coeff_lem {k : Type} [Field k] (aux_sym_5270 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ aux_sym_5270) :
    ∃ P0 : aux_sym_5270[X], P0.map aux_sym_5270.subtype = P := by
  have : P ∈ lifts aux_sym_5270.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem aux_lem_13823 {k : Type} [Field k] (aux_sym_5270 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ aux_sym_5270) :
    ∃ aux_sym_4746 : aux_sym_5270[X][X], aux_sym_4746.map (mapRingHom aux_sym_5270.subtype) = G := by
  have : G ∈ lifts (mapRingHom aux_sym_5270.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := poly_eq_of_subfield_coeff_lem aux_sym_5270 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem of_poly_complex_lem_19 (h_step_26561 : AuxNs1254) (h_step_46992 : aux_sym_280) (h_step_29835 : auxDef_1210 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (aux_sym_8921 : f.natDegree = 3) (hD : AuxNs899.AuxNs284 f t y)
    (hm : AuxNs2755 k a) (hp : auxDef_210 fun i => a i ^ N) : auxDef_13978 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := aux_decl_428 (ev (algebraMap k L) t y) a h0 (fun i => aux_lem_2037 hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set aux_sym_5270 := Subfield.closure S
  obtain ⟨e⟩ := aux_sym_268 S hS
  have hmem : ∀ x ∈ S, x ∈ aux_sym_5270 := fun x hx => Subfield.subset_closure hx
  choose aux_sym_4746 h_step_41509 using fun i =>
    aux_lem_13823 aux_sym_5270 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨aux_sym_1305, aux_sym_706⟩ := poly_eq_of_subfield_coeff_lem aux_sym_5270 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : aux_sym_1305.Separable := (separable_map aux_sym_5270.subtype).1
    (aux_sym_706 ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have h_step_24190 : Squarefree (aux_sym_1305.map e) := ((separable_map e).2 hsep).squarefree
  have h_step_7744 : (aux_sym_1305.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map aux_sym_5270.subtype, aux_sym_706, aux_sym_8921]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := complex_le_of_poly_ring_hom_lem e aux_sym_1305 h_step_24190 h_step_7744 h_step_26561 h_step_46992
  have h_step_52168 := aux_sym_6136 hD aux_sym_5270.subtype aux_sym_1305 aux_sym_706
  have h_step_50580 := aux_sym_6136 hD' e aux_sym_1305 rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp aux_sym_5270.subtype) t y (aux_sym_4746 i) := fun i => by
    rw [hG i, ← h_step_41509 i, aux_lem_7174]
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_226 (k := k) N a _ lam hl hb
  refine aux_sym_7098 (transfer (ev ((algebraMap k L).comp aux_sym_5270.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') aux_sym_5270.subtype e ?_ ?_ (aux_sym_1626 h_step_52168 h_step_50580) (aux_sym_378 e aux_sym_1305 hD')
    hC hg h_step_29835 N hN aux_sym_4746 (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem of_complex_lem_295 (h_step_26561 : AuxNs1254) (h_step_46992 : aux_sym_280) (h_step_29835 : auxDef_1210 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : AuxNs2755 k a) (hp : auxDef_210 fun i => a i ^ N) :
    auxDef_13978 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have aux_sym_7472 : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have aux_sym_6778 : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, aux_sym_7472 (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (aux_sym_7472 (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := aux_decl_428 (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set aux_sym_5270 := Subfield.closure S
  obtain ⟨e⟩ := aux_sym_268 S hS
  choose aux_sym_4746 h_step_41509 using fun i => poly_eq_of_subfield_coeff_lem aux_sym_5270 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set aux_sym_1305 : aux_sym_5270[X] := X ^ 3 - C 1
  have hfC : aux_sym_1305.map e = X ^ 3 - C 1 := by simp [aux_sym_1305]
  have h_step_24190 : Squarefree (aux_sym_1305.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have h_step_7744 : (aux_sym_1305.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := complex_le_of_poly_ring_hom_lem e aux_sym_1305 h_step_24190 h_step_7744 h_step_26561 h_step_46992
  have h_step_50580 := aux_sym_6136 hD' e aux_sym_1305 rfl
  let φ : aux_sym_5270[X] →+* L := eval₂RingHom ((algebraMap k L).comp aux_sym_5270.subtype) t
  let ψ : aux_sym_5270[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (aux_sym_4746 i) := fun i => by
    rw [hG i, ← h_step_41509 i]
    simp [φ, eval₂_map]
  have aux_sym_5181 : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply aux_sym_6778
        refine ⟨r.map aux_sym_5270.subtype, (Polynomial.map_ne_zero_iff aux_sym_5270.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (h_step_50580.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have aux_sym_8385 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => aux_sym_378 e aux_sym_1305 hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_226 (k := k) N a _ lam hl hb
  exact aux_sym_7098 (transfer φ ψ aux_sym_5270.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) aux_sym_5181 aux_sym_8385
    hC hg h_step_29835 N hN aux_sym_4746 (s1 hm) (s2 hp))

end AuxNs2486

theorem AuxNs2486 : auxDef_6279 := by
  intro h_step_16022 h_step_26561 h_step_46992 h_step_29835 k _ _ _ L _ _ N a hN h_step_25907 hgen hm hp
  rcases h_step_16022 k L h_step_25907 hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, aux_sym_8921, hD⟩
  · exact AuxNs2486.of_complex_lem_295 h_step_26561 h_step_46992 h_step_29835 N a hN t ht hm hp
  · exact AuxNs2486.of_poly_complex_lem_19 h_step_26561 h_step_46992 h_step_29835 N a hN f t y hsq aux_sym_8921 hD hm hp

end aux_sym_5167.AuxNs2095
