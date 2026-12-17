import Proofs.WittVector.WittNumberFieldMvpoly72
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe20

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
  aux_sym_10514.AuxNs4199
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
variable [AuxNs32]

namespace AuxNs2906

theorem mem_of_mvpoly_submodule_lem_8 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section aux_sym_8238
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → AuxNs265 p}

def submoduleDef_71 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → AuxNs265 p)
    (w : aux_sym_7815 (AuxNs4792 L V)) :
    Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :=
  (submoduleDef_144 p dep N y w).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

omit [Fintype L] in
theorem aux_iff_lem_1855 {w : aux_sym_7815 (AuxNs4792 L V)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} :
    Q ∈ submoduleDef_71 p dep N y w ↔ auxDef_8905 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem aux_eq_lem_7750 (w w' : aux_sym_7815 (AuxNs4792 L V)) :
    submoduleDef_71 p dep N y (w ⊓ w') = submoduleDef_71 p dep N y w ⊔ submoduleDef_71 p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem mem_of_list_lem_5 {w : aux_sym_7815 (AuxNs4792 L V)} {l : List (aux_sym_7815 (AuxNs4792 L V))}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    (h : Q ∈ submoduleDef_71 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleDef_71 p dep N y x) :
    Q ∈ submoduleDef_71 p dep N y (.listDef_3 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := aux_iff_lem_1855.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := aux_iff_lem_1855.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact aux_iff_lem_1855.2 ⟨h1, h2, h3⟩
end aux_sym_8238

theorem le_of_prime_lem_71 {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → AuxNs265 p} (x : AuxStruct7 ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y (aux_sym_1660 κ n x j) ≤
        submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y (auxDef_7199 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [auxDef_7199]
    split_ifs with h'
    · rw [aux_eq_lem_7750]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [auxDef_7199]
    split_ifs
    · rw [aux_eq_lem_7750]
      exact le_sup_of_le_left ih
    · exact ih

end AuxNs2906

open AuxNs2906

theorem aux_lem_21328 : AuxNs2906 := by
  intro h_step_23094 h_step_13978 h_step_9522 h_step_29250 h_step_29671 h_step_52194 ι κ _ _ n s k c1 c2 aux_sym_10046 aux_sym_4544 h_step_48459 p _ z ρ pl g τ γ x N hA hρ _ hN _
  have aux_sym_6327 := h_step_48459.le
  have hk : 1 ≤ k := by omega
  have aux_sym_10146 : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := aux_lt_lem_454 (s := s) hk
  have h_step_26345 : 3 ≤ auxDef_12410 k s * N := h_step_48459.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have aux_sym_6804 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : aux_sym_5202 k = k * k + k := by rw [aux_sym_5202]; ring
  have h_step_3248 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨aux_sym_1596, aux_sym_2286⟩ := h_step_9522 ι κ n s k p ρ pl aux_sym_10046 hk hρ
  obtain ⟨r, hr⟩ : ∃ r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n), r = wittMvpolyPrimeDef_24 p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n,
    U = fun j (_ : Unit) => aux_sym_2528 p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → AuxNs265 p,
    y' = mvpolyDef_76 (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := h_step_29250 h_step_23094 ι κ n s k c1 c2 aux_sym_10046 aux_sym_4544 aux_sym_6327 p z ρ pl N hρ
  have hπ := h_step_29671 h_step_23094 ι κ n s k c1 c2 aux_sym_10046 aux_sym_4544 aux_sym_6327 p z ρ pl N
  have hcp := h_step_52194 h_step_23094 ι κ n s k c1 c2 aux_sym_10046 aux_sym_4544 aux_sym_6327 p z ρ pl N
  have h_step_26491 := h_step_13978 ι κ Unit n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at aux_sym_2286 hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (aux_sym_10237 k s (j + 1) N : ℝ) ≤ aux_sym_6769 k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (aux_lt_lem_606 hk j) aux_sym_6804).le
  have aux_sym_8200 : ∀ (j : ℕ) (P : Fin (aux_sym_10237 k s (j + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n),
      (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k r τ γ U j) →
      ∏ a, aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ submoduleDef_45 p (aux_sym_2524 ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, aux_iff_lem_104]
    refine aux_le_lem_3160 ?_ (aux_le_lem_1741 (aux_le_lem_3788 j) _ (prod_mem_lem_20 hP))
    have h1 := mul_le_mul_of_nonneg_right (aux_le_lem_1124 (s := s) hk (j + 1)) aux_sym_6804.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ aux_sym_5202 k by linarith) (by linarith)
        (mul_pos (aux_lt_lem_606 hk j) aux_sym_6804).le
    linarith
  have hI : aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r ≤ submoduleDef_45 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine mem_of_mvpoly_submodule_lem_8 (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r) fun a ha =>
        aux_le_lem_3160 ?_ (aux_iff_lem_104.1 (aux_sym_2286 a))
    exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (aux_sym_10237 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n,
          (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k r τ γ U i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s),
          R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (finsetSumDef_30 k s (i + 1) * N) →
        (∏ a, aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (aux_sym_1660 κ n x i) from
    fun i P hP R h1 h2 => aux_iff_lem_1855.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_step_2433
  subst hij
  have hs : 0 < s := i.pos
  have aux_sym_5277 := mul_le_mul_of_nonneg_right (aux_lem_14459 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) aux_sym_6804.le
  have h_step_5294 := mul_le_mul_of_nonneg_right (aux_lem_14459 hk hs i.2.le) aux_sym_6804.le
  have hqm : aux_sym_5202 k * aux_sym_10237 k s (i + 1) N + finsetSumDef_30 k s (i + 1) * N ≤ finsetSumDef_30 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (aux_lt_lem_1218 hk).le
    rw [aux_eq_lem_8654 i.2]
    linarith
  have h_step_50906 : (∏ a, aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ aux_sym_8139 p (aux_sym_2524 ι κ Unit n s)
      (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_8200 i P hP) h_step_2433) (by linarith)
  refine mem_of_list_lem_5 (aux_iff_lem_1855.2 ⟨h_step_50906, h_step_26491 i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨aux_sym_671, aux_sym_7039, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 aux_sym_7039
  obtain ⟨h_step_37178, aux_sym_10825⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace h_step_37178 : (x.2.2.1 i f : ℕ) = g i := h_step_37178
  have aux_sym_2949 : g i ≤ k := h_step_37178 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_step_14399 : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 aux_sym_10825
  have h_step_39359 : (g i : ℝ) ≤ k := Nat.cast_le.2 aux_sym_2949
  show _ ∈ submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (((auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i) ⊓ aux_sym_5747 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (auxDef_2222 k s (i + 1) (x.2.2.1 i f) + auxDef_12410 k s)))
  rw [aux_eq_lem_7750, aux_eq_lem_7750, aux_eq_lem_7750, h_step_37178]
  obtain ⟨Z₀, h_step_50784⟩ : ∃ Z₀, Z₀ = submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (auxDef_7199 κ n x i) ⊔
    submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (aux_decl_973 κ n i) ⊔ submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y'
        (aux_sym_5747 κ n) ⊔
    submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (auxDef_2222 k s (i + 1) (g i) + auxDef_12410 k s))) :=
          ⟨_, rfl⟩
  have aux_sym_9791 : submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (auxDef_7199 κ n x i) ≤ Z₀ :=
    h_step_50784 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_step_25900 : submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (aux_decl_973 κ n i) ≤ Z₀ :=
    h_step_50784 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have h_step_51291 : submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y' (aux_sym_5747 κ n) ≤ Z₀ :=
      h_step_50784 ▸ le_sup_of_le_left le_sup_right
  have aux_sym_2814 : submoduleDef_71 p (aux_sym_2524 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (auxDef_2222 k s (i + 1) (g i) + auxDef_12410 k s))) ≤ Z₀ :=
    h_step_50784 ▸ le_sup_right
  rw [← h_step_50784]
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← aux_sym_5944]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * auxDef_12410 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, aux_sym_10237 k s (a + 1) N := ⟨_, rfl⟩
  have aux_sym_8407 : 3 * auxDef_12410 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have aux_sym_6691 : (b : ℝ) ≤ 3 * auxDef_12410 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * auxDef_12410 k s * N by positivity)]
  have h_step_50428 : (c : ℝ) ≤ 1 + 2 * aux_sym_6769 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (finset_sum_le_lem_28 hk i.2.le) aux_sym_6804.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : aux_sym_6769 k s (i + 1) * N < aux_sym_10237 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := aux_le_lem_4568 hk i.2
  have s2 := aux_le_lem_4751 hk i.2
  have h_step_13043 := mul_le_mul_of_nonneg_right s1 aux_sym_6804.le
  have h_step_27151 := mul_le_mul_of_nonneg_right s2 aux_sym_6804.le
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_10237 k s (i + 1) N = E + b + c := by
    have : b + c ≤ aux_sym_10237 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ aux_sym_10237 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨aux_sym_10237 k s (i + 1) N - (b + c), by omega⟩
  have h_step_42058 : (aux_sym_10237 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have aux_sym_5432 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have aux_sym_3389 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_step_42058, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ aux_sym_8787 p _ n k r ⊔ null p _ n k r τ γ U i) * submoduleDef_45
      p _ _ 1 k) ^
      aux_sym_10237 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine aux_decl_412 (y := k * k) ?_ hI ((aux_le_lem_5109 i).trans (aux_le_lem_3160 h_step_3248)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact aux_le_lem_3160 (mul_le_mul_of_nonneg_right h_step_39359 (by linarith))
          (aux_mem_lem_1507 (aux_iff_lem_104.1 (aux_sym_1596 i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((aux_sym_5944 _).2 ?_)
      have hg : auxDef_2222 k s (i + 1) (g i) = g i *
          (aux_sym_6769 k s (i + 1) - 2 * aux_sym_6769 k s i - 4 * auxDef_12410 k s) - 4 * auxDef_12410 k s := by
        rw [auxDef_2222, aux_sym_2037, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            aux_sym_6769 k s (i + 1) - 2 * aux_sym_6769 k s i - 4 * auxDef_12410 k s by linarith) h_step_14399
        linarith
      have := aux_iff_lem_1855.2 (hπ i (auxDef_2222 k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (aux_sym_6769 k s (i + 1) - 2 * aux_sym_6769 k s i - 4 * auxDef_12410 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (aux_sym_3570 (aux_iff_lem_104.2 hC) h_step_2433) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_39359 aux_sym_5432)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [aux_eq_lem_7750] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_step_25900 aux_sym_2814 this
    · rw [aux_sym_8787, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine mem_of_mvpoly_submodule_lem_8 (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (aux_sym_5944 _).2 ?_
      have h1 := aux_iff_lem_1923.1 (aux_le_lem_8109 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 (aux_le_lem_1741 inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := aux_iff_lem_1855.2 (hY i a _ _ (by linarith) (aux_sym_3570 (aux_iff_lem_104.2 hC) h_step_2433)
          (by push_cast; linarith))
      rw [aux_eq_lem_7750] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_step_25900 h_step_51291 this
    · rw [hc]
      refine finset_sum_le_of_submodule_lem_2 (fun a => aux_sym_10237 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine le_of_prod_lem_7 (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (aux_sym_5944 _).2 ?_) ha
      have hC' : C ∈ submoduleDef_45 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine aux_le_lem_3160 ?_ hC
        have := mul_le_mul_of_nonneg_left h_step_3248 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (aux_sym_3570 (aux_sym_8200 j P' hP') h_step_2433)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (aux_sym_240 p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J aux_sym_5952 => ?_)).1 (h_step_25900 (aux_iff_lem_1855.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aux_sym_9791 (le_of_prime_lem_71 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ (⟨j, hjs⟩ : Fin s))) (auxDef_10970 k s (i + 1) * N) :=
            aux_sym_6919.2 fun a ha =>
          (aux_lem_31732 (aux_le_lem_9069 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (aux_sym_6919.1 hR1 a ha)
        refine aux_le_lem_3160 ?_ (aux_sym_3570 ((hS J aux_sym_5952).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (aux_le_lem_4435 hk (show j + 1 < i + 1 by omega) i.2) aux_sym_6804.le
        show _ ≤ auxDef_10970 k s (j + 1) * N
        linarith
      · refine aux_le_lem_3160 ?_ (aux_sym_3570 (hS J aux_sym_5952).2.1 h_step_2433)
        have := mul_le_mul_of_nonneg_right (aux_le_lem_8336 hk (show j + 1 ≤ i from hj) i.2.le) aux_sym_6804.le
        show _ ≤ finsetSumDef_30 k s (j + 1) * N
        linarith
  exact hle (prod_mem_lem_20 fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
