module
public import Proofs.Derivation.DerivationKaehlerMvpoly7
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_lem_6966 {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : aux_sym_388 b p) :
    aux_sym_388 b' p :=
  (aux_lem_31905 σ σ b b' p 0).1 h hp

private theorem aux_sym_10023 {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 b p) :
    aux_sym_388 b (rename f p) :=
  (aux_lem_31905 σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem of_mvpoly_lem_249 {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : aux_sym_388 b q) :
    aux_sym_388 (b + 2) (1 - X i * q) := by
  have h_step_55377 : aux_sym_388 (b + 1) (X i * q) := by
    have h := (aux_lem_31905 σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((aux_lem_31905 σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : aux_sym_388 (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (aux_lem_31905 σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : aux_sym_388 (b + 1) (-(X i * q)) := (aux_lem_31905 σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 h_step_55377
  have h := (aux_lem_31905 σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem aeval_of_mvpoly_lem_11 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem aux_eq_lem_9524 (P : AuxNs3551 g M) :
    aux_decl_31 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) = P.aux_decl_323 := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : aux_sym_10545 g →+* auxDef_9557 g := localizationRingHomDef_4 g
  have h : aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) F = e (aeval P.auxDef_10981 F) :=
    (aeval_of_mvpoly_lem_11 e P.auxDef_10981 F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem aux_sym_7359 {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have aux_sym_5181 : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := aux_sym_5181 hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem ideal_mem_of_mvpoly_card_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.AuxNs73 ≤ B) (f : Fin (G s) → MvPolynomial P.AuxNs73 ℤ)
    (hf : ∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 (G s) (f j))
    (hgen : ∀ F ∈ P.aux_decl_323, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.AuxNs73 ℤ) (h_step_13759 : ∀ a, aux_sym_388 B (V a))
    (q : MvPolynomial P.AuxNs73 ℤ) (hqb : aux_sym_388 B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.aux_decl_323 ⊔ Ideal.span (Set.range V) with aux_sym_5952
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.AuxNs73 ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.aux_sym_266 (i := 1) (hG.1 hsB) h2B
  have aux_sym_4104 : B + 2 ≤ G^[2] B := hG.aux_le_lem_9459 2 B
  have h_step_22058 : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.AuxNs73 ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have aux_sym_7917 : ∀ j, aux_sym_388 (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact aux_sym_10023 _ (aux_lem_6966 h_step_22058 (hf j).2)
    · exact aux_sym_10023 _ (aux_lem_6966 (by omega) (h_step_13759 a))
    · exact aux_lem_6966 aux_sym_4104 (of_mvpoly_lem_249 _ (aux_sym_10023 _ hqb))
  have hz : ∀ x : P.AuxNs73 ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h_step_55918 : ∀ p : MvPolynomial P.AuxNs73 ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← h_step_55918]; exact hcon (Sum.inl (Sum.inl j))
    have h_step_2787 : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← h_step_55918]; exact hcon (Sum.inl (Sum.inr a))
    have h_step_35628 : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (h_step_2787 a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := h_step_35628 hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, h_step_55918, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.AuxNs73 ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard aux_sym_7917 hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := aux_sym_7359 J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem ideal_lt_of_mvpoly_alg_hom_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B : ℕ} (hP : AuxNs2734 P s) (hsB : s ≤ B) (h_step_52168 : auxDef_2144 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (h_step_39649 : ∀ f, aux_sym_388 B (W f)) (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    (h_step_46571 : ∀ E, aux_sym_388 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n))
    (h_step_24646 : ∀ k, aux_sym_388 B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, h_step_38102⟩ := P.ideal_lt_of_mvpoly_alg_hom_lem_3 h_step_52168.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hP.sized
  have hc := aux_sym_9871.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.AuxNs73 ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have h_step_31858 : Fintype.card (Fin g → aux_sym_10374 g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (AuxNs1828.mk (auxDef_9557 g) τ y hy) s P.AuxNs73
    (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) ⟨aux_sym_9871.1, by simp only [Fintype.card_sum]; omega,
      fun l => aux_sym_9871.2.2 (Sum.inl l)⟩
  rw [aux_eq_lem_9524] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact ideal_mem_of_mvpoly_card_lem_2 hG hT hsB hI f hf hgen hframe W h_step_39649 (ch k) (h_step_24646 k) hN₀ (h_step_38102 k).1
  · exact ideal_mem_of_mvpoly_card_lem_2 hG hT hsB hI f hf hgen h_step_31858 D h_step_46571 (ch k) (h_step_24646 k) hN₀ (h_step_38102 k).2

end aux_sym_5167.aux_sym_6953.AuxNs5683
