import Proofs.WittVector.WittMvpolySubmodule119

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (mvpolyFinsetProdDef_8)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905 AuxNs2962 primeSumDef_3 aux_decl_96)

namespace AuxNs5319

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def AuxNs2886 (ω : AuxNs4792 r → ℝ) (lam : ℝ) (x : WittVector p (AuxStruct4 K (auxDef_994 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K ω (lam * p ^ j / p ^ m)

theorem aux_sym_6652 {ω : AuxNs4792 r → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K (auxDef_994 r m)}
    (h : Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

theorem AuxNs2886.mono {ω : AuxNs4792 r → ℝ} {lam h_step_53604 : ℝ} {x : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (h : AuxNs2886 p K r m ω lam x) (hle : lam ≤ h_step_53604) : AuxNs2886 p K r m ω h_step_53604 x := fun j hj =>
  aux_sym_6652 (h j hj) (by gcongr)

variable {ω : AuxNs4792 r → ℝ}

theorem AuxNs2886.mul (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K r m ω lam x) (hy : AuxNs2886 p K r m ω mu y) :
    AuxNs2886 p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (auxDef_994 r m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).1

theorem AuxNs2886.add (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K r m ω lam x) (hy : AuxNs2886 p K r m ω mu y) :
    AuxNs2886 p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (auxDef_994 r m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).2.1

theorem AuxNs2886.aux_sym_60 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (aux_sym_6910 : 0 ≤ lam) (h_step_53620 : 0 ≤ mu) (hx : AuxNs2886 p K r m ω lam x) (hy : AuxNs2886 p K r m ω mu y) :
    AuxNs2886 p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (auxDef_994 r m) m ω hω).1 x y lam mu aux_sym_6910 h_step_53620 hx hy j hj).2.2

theorem AuxNs2886.const (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    AuxNs2886 p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (auxDef_994 r m) m ω hω).2.2.1 c j

theorem AuxNs2886.aux_sym_3790 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) (l : AuxNs4792 r) :
    AuxNs2886 p K r m ω (ω l) (aux_sym_3790 p (auxDef_994 r m) K l) :=
  (hW p K (auxDef_994 r m) m ω hω).2.2.2 l rfl

theorem AuxNs2886.aux_sym_8355 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam)
    {c : AuxStruct4 K (auxDef_994 r m)}
    (hc : c ∈ submoduleDef_45 p (auxDef_994 r m) K ω (lam / p ^ m)) :
        AuxNs2886 p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (auxDef_994 r m) m ω hω).2.1 c lam aux_sym_6910 hc

omit [Fact p.Prime] in
theorem AuxNs2886.aux_lem_572 {lam : ℝ} {x : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (h : AuxNs2886 p K r m ω lam x) :
    x.coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem AuxNs2886.pow (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam)
    {x : WittVector p (AuxStruct4 K (auxDef_994 r m))} (hx : AuxNs2886 p K r m ω lam x) (n : ℕ) :
    AuxNs2886 p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := AuxNs2886.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) aux_sym_6910 hx

theorem AuxNs2886.aux_decl_100 (hW : AuxNs4905) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (hf : ∀ i ∈ s, AuxNs2886 p K r m ω lam (f i)) :
    AuxNs2886 p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := AuxNs2886.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω aux_sym_6910 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev auxDef_13727 : aux_sym_384 (auxDef_994 r m) := ⟨(AuxNs4792.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def wittSubringDef : Subring (WittVector p (AuxStruct4 K (auxDef_994 r m))) :=
  (WittVector.map (supported K {v : aux_sym_384 (auxDef_994 r m) | v ≠ auxDef_13727 r m}).val.toRingHom).range

theorem coeff_iff_of_witt_lem_2 {x : WittVector p (AuxStruct4 K (auxDef_994 r m))} :
    x ∈ wittSubringDef p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : aux_sym_384 (auxDef_994 r m) | v ≠ auxDef_13727 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_of_witt_lem_11 {x : WittVector p (AuxStruct4 K (auxDef_994 r m))} (hx : x ∈ wittSubringDef p K r m)
    (j : ℕ) :
    auxDef_13727 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeff_iff_of_witt_lem_2.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem witt_ring_hom_mem_lem_4 (c : WittVector p K) :
    WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m)) c ∈ wittSubringDef p K r m :=
  coeff_iff_of_witt_lem_2.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aux_mem_lem_1595 {l : AuxNs4792 r} (hl : l ≠ AuxNs4792.beta) :
    aux_sym_3790 p (auxDef_994 r m) K l ∈ wittSubringDef p K r m :=
  coeff_iff_of_witt_lem_2.2 fun j => by
    simp only [aux_sym_3790, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : aux_sym_384 (auxDef_994 r m) => v.1.1) he)
    · exact zero_mem _

theorem witt_mem_lem_2 {c : AuxStruct4 K (auxDef_994 r m)}
    (hc : c ∈ supported K {v : aux_sym_384 (auxDef_994 r m) | v ≠ auxDef_13727 r m}) :
    WittVector.teichmuller p c ∈ wittSubringDef p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem aux_lem_713 [CharP K p] (hInv : AuxNs3318) (y : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    ∃ w : WittVector p (AuxStruct4 K (auxDef_994 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : AuxNs4792 r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → AuxNs2886 p K r m ω lam y →
        AuxNs2886 p K r m ω (m * lam) w) ∧
      (y ∈ wittSubringDef p K r m → w ∈ wittSubringDef p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (auxDef_994 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam aux_sym_6910 hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam aux_sym_6910 hω hy j hj
  · intro hy
    refine coeff_iff_of_witt_lem_2.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v aux_sym_6589 => ?_
      rintro rfl
      exact h3 (auxDef_13727 r m) (fun i _ => coeff_of_witt_lem_11 hy i) j hj aux_sym_6589
    · exact zero_mem _

theorem witt_prod_lem {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 -
        WittVector.map C (θ u) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) := by
  simp [wittMvpolyRingHomDef_2, auxDef_6697, eval₂_prod]

theorem witt_prod_lem_3 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    auxDef_7047 p K r m (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.beta ^ r * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_216 := by
  rw [witt_prod_lem]
  simp [auxDef_7047, wittMvpolyProdDef_2, mvpolyDef_215, eval₂_prod]

theorem coeff_aeval_of_witt_lem [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84]
            (mvpolyFinsetProdDef_8 (aux_decl_96 p K m g₀) (fun w => aux_decl_96 p K m (θ w)) v)) =
      (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (AuxStruct4 K (auxDef_994 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (AuxStruct4 K (auxDef_994 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittFinsetProdDef, map_mul, map_prod]
  simp [mvpolyFinsetProdDef_8, aux_decl_96, iterateFrobenius_def, aux_sym_2528, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (AuxStruct4 K (auxDef_994 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : AuxNs4792 r → ℝ}

theorem aux_le_lem_9091 (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ auxDef_3049 q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem aux_le_lem_6325 : τ AuxNs4792.aux_sym_1845 ≤ auxDef_3049 q r τ := le_max_left _ _

theorem aux_le_lem_7881 : τ AuxNs4792.aux_decl_84 ≤ auxDef_3049 q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem aux_le_lem_168 (hq : 1 ≤ q) :
    r * τ AuxNs4792.beta + τ AuxNs4792.aux_sym_216 ≤ q * auxDef_3049 q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ AuxNs4792.beta + τ AuxNs4792.aux_sym_216) / q ≤ auxDef_3049 q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem witt_lem_66 (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    AuxNs2886 p K r m τ (auxDef_3049 q r τ) (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 -
      WittVector.map C θ * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) := by
  have h := (AuxNs2886.aux_sym_3790 (p := p) (K := K) (m := m) hW hτ AuxNs4792.aux_decl_84).aux_sym_60 hW hτ (hτ _)
    (by simpa using hτ AuxNs4792.aux_sym_1845) ((AuxNs2886.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (AuxNs2886.aux_sym_3790 hW hτ AuxNs4792.aux_sym_1845))
  refine h.mono (max_le aux_le_lem_7881 ?_)
  simpa using aux_le_lem_6325

theorem of_witt_lem_11 (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    AuxNs2886 p K r m τ (((q : ℝ) - 1) * auxDef_3049 q r τ) (wittFinsetProdDef p K r m g₀ θ v) := by
  have hχ := aux_le_lem_9091 (q := q) hτ
  have h := (AuxNs2886.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (AuxNs2886.aux_decl_100 hW hτ hχ (Finset.univ.erase v) _ fun u _ => witt_lem_66 hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem prod_of_witt_lem (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    AuxNs2886 p K r m τ (q * auxDef_3049 q r τ)
        (wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := aux_le_lem_9091 (q := q) hτ
  have h := (AuxNs2886.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (AuxNs2886.aux_decl_100 hW hτ hχ Finset.univ _ fun u _ => witt_lem_66 hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [witt_prod_lem]
  exact h

theorem witt_lem_59 (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    AuxNs2886 p K r m τ (q * auxDef_3049 q r τ)
      (WittVector.map C c * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.beta ^ r * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_216) := by
  have hb : 0 ≤ (r : ℝ) * τ AuxNs4792.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((AuxNs2886.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((AuxNs2886.aux_sym_3790 hW hτ AuxNs4792.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (AuxNs2886.aux_sym_3790 hW hτ AuxNs4792.aux_sym_216)
  exact h.mono (by linarith [aux_le_lem_168 (τ := τ) hq])

theorem witt_lem_45 (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    AuxNs2886 p K r m τ (q * auxDef_3049 q r τ)
      (WittVector.map C c * auxDef_7047 p K r m (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * auxDef_3049 q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_9091 hτ)
  have hb : 0 ≤ (r : ℝ) * τ AuxNs4792.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [witt_prod_lem_3, ← map_pow]
  have h1 := (AuxNs2886.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (prod_of_witt_lem hW hτ g₀ θ)
  have h2 := ((AuxNs2886.aux_sym_3790 (p := p) (K := K) (m := m) hW hτ AuxNs4792.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (AuxNs2886.aux_sym_3790 hW hτ AuxNs4792.aux_sym_216)
  have h3 := h1.aux_sym_60 hW hτ (by linarith) (by linarith [hτ AuxNs4792.aux_sym_216]) h2
  have h4 := (AuxNs2886.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (aux_le_lem_168 hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : AuxNs4792 r → ℝ}

theorem witt_coeff_mem_lem_2 (hW : AuxNs4905) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (AuxStruct4 K (auxDef_994 r m))} (θ : WittVector p K)
    (hy : AuxNs2886 p K r m τ (((q : ℝ) - 1) * auxDef_3049 q r τ) y)
    (hw : AuxNs2886 p K r m τ (m * (((q : ℝ) - 1) * auxDef_3049 q r τ)) w)
    (hY : AuxNs2886 p K r m τ (q * auxDef_3049 q r τ) Y)
    (aux_sym_5944 : AuxNs2886 p K r m τ (q * auxDef_3049 q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ submoduleDef_45 p (auxDef_994 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * auxDef_3049 q r τ) / p ^ m) ∧
    AuxNs2886 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) ∧
    AuxNs2886 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
        Y * w) ∧
    AuxNs2886 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ) (Z * w) := by
  have hχ : 0 ≤ auxDef_3049 q r τ := aux_le_lem_9091 hτ
  have aux_sym_1386 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * auxDef_3049 q r τ := mul_nonneg aux_sym_1386 hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * auxDef_3049 q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * auxDef_3049 q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * auxDef_3049 q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ submoduleDef_45 p (auxDef_994 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * auxDef_3049 q r τ) / p ^ m) := by
    have := aux_mem_lem_1507 hy.aux_lem_572 (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (AuxNs2886.aux_sym_8355 hW hτ h1 hc).mul hW hτ h1 (hτ _) (AuxNs2886.aux_sym_3790 hW hτ AuxNs4792.aux_sym_1845)
  have hL' : AuxNs2886 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) :=
    hL.mono (by nlinarith [aux_le_lem_6325 (q := q) (τ := τ)])
  have h_step_35996 := hY.mul hW hτ h3 h2 hw
  have h_step_10824 := aux_sym_5944.mul hW hτ h3 h2 hw
  have h_step_14401 := (AuxNs2886.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, h_step_10824.mono (le_of_eq (by ring))⟩
  refine (h_step_14401.add hW hτ (by linarith) (by linarith) h_step_35996).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem witt_coeff_mem_lem (hW : AuxNs4905) (h_step_10764 : AuxNs2962) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (AuxStruct4 K (auxDef_994 r m))} (θ : WittVector p K)
    (hy : AuxNs2886 p K r m τ (((q : ℝ) - 1) * auxDef_3049 q r τ) y)
    (hw : AuxNs2886 p K r m τ (m * (((q : ℝ) - 1) * auxDef_3049 q r τ)) w)
    (hY : AuxNs2886 p K r m τ (q * auxDef_3049 q r τ) Y)
    (aux_sym_5944 : AuxNs2886 p K r m τ (q * auxDef_3049 q r τ) Z)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ submoduleDef_45 p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        primeSumDef_3 p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p
                (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
              Y * w]
          ![0, Z * w] ∈
      submoduleDef_45 p (auxDef_994 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * auxDef_3049 q r τ) := by
  obtain ⟨hc, hL, hx1, h_step_10824⟩ := witt_coeff_mem_lem_2 hW hτ hq θ hy hw hY aux_sym_5944
  have hχ : 0 ≤ auxDef_3049 q r τ := aux_le_lem_9091 hτ
  have aux_sym_1386 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ := mul_nonneg (by nlinarith) hχ
  have aux_sym_8976 := h_step_10764 p K (auxDef_994 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 hc (p ^ m * D - N₀)) aux_sym_8976) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * auxDef_3049 q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * auxDef_3049 q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * auxDef_3049 q r τ * (N₀ / p ^ m)) =
        auxDef_3049 q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, h_step_10824 j hj⟩

end Root

end AuxNs5319
end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
