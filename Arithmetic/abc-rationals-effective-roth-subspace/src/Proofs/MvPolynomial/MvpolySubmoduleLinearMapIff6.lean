import Proofs.MvPolynomial.MvpolyPrimeLog10
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

section h_step_44765
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem aux_iff_lem_104 {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n} {x : ℝ} :
    aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDef_45 p (aux_sym_319.aux_sym_7386 ι κ φ n s)
        _ 1 x ↔ Q ∈ submoduleDef_45 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = aux_sym_319.aux_sym_7386 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => aux_sym_6919.2 fun a ha => ?_, fun hQ => AuxNs2270.aux_mem_lem_1915 h (ω := 1) hQ⟩
  have inj : Function.Injective (aux_sym_319.auxDef_11643 (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : aux_sym_319.AuxNs6835 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (aux_sym_319.auxDef_11643 (κ := κ) (φ := φ) (s := s) n v).1.2 = (aux_sym_319.auxDef_11643 (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := aux_sym_6919.1 hQ (Finsupp.mapDomain (aux_sym_319.auxDef_11643 n) a) (by
    rw [aux_sym_319.algHomPrimeDef_14, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (AuxNs2270.aux_eq_lem_12973 h 1 a).symm.trans_le this

private theorem aux_le_lem_9069 {i j : Fin s} (h : j ≤ i) (l : aux_sym_319.AuxNs6835 ι κ φ s) : aux_sym_5845
    (aux_sym_319.aux_sym_7844 κ j) l ≤ aux_sym_5845
    (aux_sym_319.aux_sym_7844 κ i) l := by
  have sub : l ∈ aux_sym_319.aux_sym_7844 (ι := ι) (φ := φ) κ j → l ∈ aux_sym_319.aux_sym_7844 (ι := ι)
      (φ := φ) κ i := by
    simp only [aux_sym_319.aux_sym_7844, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold aux_sym_5845
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem aux_le_lem_4401 {N : ℝ} {y : aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) →
    aux_sym_319.AuxNs6835 ι κ φ s → ℤ}
    (x : auxDef_1677 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y (auxDef_14131 κ n x j)
        ≤ aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y
        (auxDef_9583 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [auxDef_9583, dif_pos j.2, aux_sym_319.aux_lem_7178]
    exact le_sup_right
  | succ i _ ih =>
    rw [auxDef_9583]
    split_ifs
    · rw [aux_sym_319.aux_lem_7178]
      exact le_sup_of_le_left ih
    · exact ih
end h_step_44765


theorem aux_lem_14811 : auxDef_8446 := by
  intro h1f h_step_13978 h_step_9522 h_step_29250 h_step_29671 h_step_52194 ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 h_step_48459 z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have aux_sym_6327 := h_step_48459.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := aux_sym_319.aux_lt_lem_1153 (s := s) hk
  have h_step_26345 : 3 ≤ aux_sym_319.auxDef_348 k s * N := h_step_48459.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have aux_sym_6804 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : aux_sym_319.auxDef_12514 k = k * k + k := by rw [aux_sym_319.auxDef_12514]; ring
  have h_step_3248 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨aux_sym_1596, aux_sym_2286⟩ := h_step_9522 ι κ φ n s k ρ u p aux_sym_10046 hρ hu
  obtain ⟨r, hr⟩ : ∃ r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n),
    r = fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n,
    U = fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := h_step_29250 h1f ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hρ hy
  have hπ := h_step_29671 h1f ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hu hy
  have hcp := h_step_52194 h1f ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hy
  have h_step_26491 := h_step_13978 ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 g τ γ x p N hA hN
  rw [← hr] at aux_sym_2286 hY ⊢
  rw [← hU]
  have hm : ∀ j, (aux_sym_319.auxDef_305 k s (j + 1) N : ℝ) ≤ aux_sym_319.auxDef_10795 k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (aux_sym_319.aux_lt_lem_187 hk j) aux_sym_6804).le
  have aux_sym_8200 : ∀ (j : ℕ) (P : Fin (aux_sym_319.auxDef_305 k s (j + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
      fun _ : ι => n),
      (∀ a, P a ∈ aux_sym_319.submodulePrimeIInfDef p n k r τ γ U j) →
      ∏ a, aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ submoduleDef_45 p (aux_sym_319.aux_sym_7386
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, aux_iff_lem_104]
    refine aux_sym_319.aux_lem_27139 ?_ (aux_sym_319.aux_le_lem_4768 (aux_sym_319.aux_le_lem_1782 j) _ (prod_mem_lem_20
        hP))
    have h1 := mul_le_mul_of_nonneg_right (aux_sym_319.aux_le_lem_7398 (s := s) hk (j + 1))
        aux_sym_6804.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ aux_sym_319.auxDef_12514 k
            by linarith) (by linarith) (mul_pos (aux_sym_319.aux_lt_lem_187 hk j) aux_sym_6804).le
    linarith
  have hI : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r ≤ submoduleDef_45 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine mem_of_mvpoly_submodule_lem_7 (ev (aux_sym_1256.aux_sym_7932 p)
        (fun _ : κ => n) r) fun a ha => aux_sym_319.aux_lem_27139 ?_
        (aux_iff_lem_104.1 (aux_sym_2286 a))
    exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (aux_sym_319.auxDef_305 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n, (∀ a,
          P a ∈ aux_sym_319.submodulePrimeIInfDef p n k r τ γ U i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_319.aux_sym_7386 ι κ φ n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845
          (aux_sym_319.aux_sym_7844 κ i)) (aux_sym_319.auxDef_13431 k s
          (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (aux_sym_319.finsetSumDef_42 k s (i + 1) * N) →
        (∏ a, aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ aux_sym_319.submoduleDef_35
            p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y'
            (auxDef_14131 κ n x i) from
    fun i P hP R h1 h2 => aux_sym_319.aux_iff_lem_1803.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_step_2433
  subst hij
  have hs : 0 < s := i.pos
  have aux_sym_5277 := mul_le_mul_of_nonneg_right (aux_sym_319.aux_le_lem_1586 hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      aux_sym_6804.le
  have h_step_5294 := mul_le_mul_of_nonneg_right (aux_sym_319.aux_le_lem_1586 hk hs i.2.le) aux_sym_6804.le
  have hqm : aux_sym_319.auxDef_12514 k * aux_sym_319.auxDef_305 k s (i + 1) N + aux_sym_319.finsetSumDef_42 k s (i + 1)
      * N ≤ aux_sym_319.finsetSumDef_42 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (aux_sym_319.aux_lt_lem_459 hk).le
    rw [aux_sym_319.aux_eq_lem_7018 i.2]
    linarith
  have h_step_50906 : (∏ a, aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ aux_sym_8139 p
      (aux_sym_319.aux_sym_7386 ι κ φ n s)
      (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_8200 i P hP) h_step_2433) (by linarith)
  refine aux_sym_319.mem_of_list_lem_49 (aux_sym_319.aux_iff_lem_1803.2 ⟨h_step_50906, h_step_26491 i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, aux_sym_7039, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 aux_sym_7039
  obtain ⟨h_step_37178, aux_sym_10825⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have aux_sym_2949 : g i f ≤ k := h_step_37178 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_step_14399 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 aux_sym_10825
  have h_step_39359 : (g i f : ℝ) ≤ k := Nat.cast_le.2 aux_sym_2949
  show _ ∈ aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (((auxDef_9583 κ n x i ⊓
      finsetDef_76 κ n i) ⊓ aux_sym_319.auxDef_7834 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (aux_sym_319.auxDef_11084 k s (i + 1) (x.2.2.1 i
        f) + aux_sym_319.auxDef_348 k s)))
  rw [aux_sym_319.aux_lem_7178, aux_sym_319.aux_lem_7178, aux_sym_319.aux_lem_7178, h_step_37178]
  obtain ⟨Z₀, h_step_50784⟩ : ∃ Z₀, Z₀ = aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y'
      (auxDef_9583 κ n x i) ⊔ aux_sym_319.submoduleDef_35 p
      (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (finsetDef_76 κ n i) ⊔
    aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (aux_sym_319.auxDef_7834 κ n) ⊔
        aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (aux_sym_319.auxDef_11084 k s (i + 1) (g i f) +
          aux_sym_319.auxDef_348 k s))) := ⟨_,
          rfl⟩
  have aux_sym_9791 : aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (auxDef_9583 κ n x i) ≤ Z₀ :=
    h_step_50784 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_step_25900 : aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (finsetDef_76 κ n i) ≤ Z₀ := h_step_50784 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have h_step_51291 : aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y' (aux_sym_319.auxDef_7834 κ n) ≤
      Z₀ := h_step_50784 ▸ le_sup_of_le_left le_sup_right
  have aux_sym_2814 : aux_sym_319.submoduleDef_35 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (aux_sym_319.auxDef_11084 k s (i + 1)
          (g i f) + aux_sym_319.auxDef_348 k s))) ≤ Z₀ := h_step_50784 ▸ le_sup_right
  rw [← h_step_50784]
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← aux_sym_5944]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * aux_sym_319.auxDef_348 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, aux_sym_319.auxDef_305 k s (a + 1) N := ⟨_, rfl⟩
  have aux_sym_8407 : 3 * aux_sym_319.auxDef_348 k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have aux_sym_6691 : (b : ℝ) ≤ 3 * aux_sym_319.auxDef_348 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * aux_sym_319.auxDef_348 k s * N by positivity)]
  have h_step_50428 : (c : ℝ) ≤ 1 + 2 * aux_sym_319.auxDef_10795 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (aux_sym_319.finset_sum_le_lem_20 hk i.2.le) aux_sym_6804.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : aux_sym_319.auxDef_10795 k s (i + 1) * N < aux_sym_319.auxDef_305 k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := aux_sym_319.aux_le_lem_4778 hk i.2
  have s2 := aux_sym_319.aux_le_lem_2389 hk i.2
  have h_step_13043 := mul_le_mul_of_nonneg_right s1 aux_sym_6804.le
  have h_step_27151 := mul_le_mul_of_nonneg_right s2 aux_sym_6804.le
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_319.auxDef_305 k s (i + 1) N = E + b + c := by
    have : b + c ≤ aux_sym_319.auxDef_305 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ aux_sym_319.auxDef_305 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨aux_sym_319.auxDef_305 k s (i + 1) N - (b + c), by omega⟩
  have h_step_42058 : (aux_sym_319.auxDef_305 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have aux_sym_5432 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have aux_sym_3389 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_step_42058, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ aux_sym_8787 p _ n k r ⊔ null p _ n k r τ γ U i) * submoduleDef_45 p _ _ 1 k) ^
      aux_sym_319.auxDef_305 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine aux_sym_319.aux_le_lem_6291 (y := k * k) ?_ hI ((aux_sym_319.aux_le_lem_5271 i).trans
        (aux_sym_319.aux_lem_27139 h_step_3248)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact aux_sym_319.aux_lem_27139 (mul_le_mul_of_nonneg_right h_step_39359
          (by linarith)) (aux_mem_lem_1507 (aux_iff_lem_104.1 (aux_sym_1596 i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((aux_sym_5944 _).2 ?_)
      have hg : aux_sym_319.auxDef_11084 k s (i + 1) (g i f) = g i f * (aux_sym_319.auxDef_10795 k s
          (i + 1) - 2 * aux_sym_319.auxDef_10795 k s i - 4 * aux_sym_319.auxDef_348 k s) - 4 *
              aux_sym_319.auxDef_348 k s := by
        rw [aux_sym_319.auxDef_11084, aux_sym_319.auxDef_7025, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ aux_sym_319.auxDef_10795 k s
            (i + 1) - 2 * aux_sym_319.auxDef_10795 k s i - 4 * aux_sym_319.auxDef_348 k s by linarith) h_step_14399
        linarith
      have := aux_sym_319.aux_iff_lem_1803.2 (hπ i f (aux_sym_319.auxDef_11084 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (aux_sym_319.auxDef_10795 k s (i + 1) - 2 * aux_sym_319.auxDef_10795 k s i - 4 *
            aux_sym_319.auxDef_348 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (aux_sym_3570 (aux_iff_lem_104.2 hC) h_step_2433) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_39359 aux_sym_5432)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [aux_sym_319.aux_lem_7178] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_step_25900 aux_sym_2814 this
    · rw [aux_sym_8787, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine mem_of_mvpoly_submodule_lem_7 (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (aux_sym_5944 _).2 ?_
      have h1 := aux_iff_lem_1923.1 (aux_sym_319.aux_le_lem_2701 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 (aux_sym_319.aux_le_lem_4768 inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := aux_sym_319.aux_iff_lem_1803.2 (hY i a _ _
          (by linarith) (aux_sym_3570 (aux_iff_lem_104.2 hC) h_step_2433) (by push_cast; linarith))
      rw [aux_sym_319.aux_lem_7178] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_step_25900 h_step_51291 this
    · rw [hc]
      refine aux_sym_319.finset_sum_le_of_submodule_lem
          (fun a => aux_sym_319.auxDef_305 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine le_of_prod_lem_4 (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (aux_sym_5944 _).2 ?_) ha
      have hC' : C ∈ submoduleDef_45 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine aux_sym_319.aux_lem_27139 ?_ hC
        have := mul_le_mul_of_nonneg_left h_step_3248 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (aux_sym_3570 (aux_sym_8200 j P' hP') h_step_2433) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (aux_sym_319.algHomPrimeDef_14 p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J aux_sym_5952 => ?_)).1 (h_step_25900 (aux_sym_319.aux_iff_lem_1803.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aux_sym_9791 (aux_le_lem_4401 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_319.aux_sym_7844 κ (⟨j, hjs⟩ : Fin s))) (aux_sym_319.auxDef_13431
          k s (i + 1) * N) :=
          aux_sym_6919.2 fun a ha =>
          (aux_lem_31732 (aux_le_lem_9069 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (aux_sym_6919.1 hR1 a ha)
        refine aux_sym_319.aux_lem_27139 ?_ (aux_sym_3570 ((hS J aux_sym_5952).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (aux_sym_319.aux_le_lem_3481 hk (show j + 1 < i + 1
            by omega) i.2) aux_sym_6804.le
        show _ ≤ aux_sym_319.auxDef_13431 k s (j + 1) * N
        linarith
      · refine aux_sym_319.aux_lem_27139 ?_ (aux_sym_3570 (hS J aux_sym_5952).2.1 h_step_2433)
        have := mul_le_mul_of_nonneg_right (aux_sym_319.aux_le_lem_947 hk (show j + 1 ≤ i from hj)
            i.2.le) aux_sym_6804.le
        show _ ≤ aux_sym_319.finsetSumDef_42 k s (j + 1) * N
        linarith
  exact hle (prod_mem_lem_20 fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end aux_sym_4781.AuxNs6241
