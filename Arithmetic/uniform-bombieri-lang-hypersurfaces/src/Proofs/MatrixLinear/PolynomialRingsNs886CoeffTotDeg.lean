import Proofs.MatrixLinear.MatrixLinearNs800ArtinGaloisMem
import Proofs.ArtinGalois.UniformBoundsSubmodule248

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs800.PolynomialRingsNs886
open ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set UniformBounds Classical Pointwise
theorem coeff_tot_deg_le_of_abs_lem {S : Type} [CommSemiring S] (T v w : S) (q m j : ℕ) : (T ^ (q * m) * v) ^ j * (T ^ q * w) = T ^ (q * (m * j + 1)) * (v ^ j * w) := by ring
theorem matrixLinearDef_1088 {S : Type} [CommSemiring S] (M B K : S) (q m j : ℕ) : (M * B ^ (q * m)) ^ j * K = B ^ (q * (m * j)) * (M ^ j * K) := by ring
variable {k Ω R L σ τ κ I Λ : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
theorem matrixDetDef_36 (O : ValuationSubring L) (f : R →* L) {w : Set R} {γ : O.ValueGroup} (h : ∀ x ∈ w, O.valuation (f x) ≤ γ) (N : ℕ) : ∀ x ∈ w ^ N, O.valuation (f x) ≤ γ ^ N := by
  induction N with
  | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; simp [hx]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [map_mul, map_mul]
    exact mul_le_mul' (ih a ha) (h b hb)
omit [DecidableEq κ] in
theorem complexAnalyticDef_2 {p m j : ℕ} (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) (y : κ → R) {U H F : Submodule Ω R} {ρ η : R}
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (hp : p = m * j + 1) (p2 : 2 ≤ p) (hη : η ∈ H) (on : ∀ g ∈ U ^ j * H, C g ∈ F) (c : Ω) (α : κ → Fin p) :
    ∀ x ∈ insert 1 (range y), C (c • (ρ ^ j * η * ∏ i, y i ^ (α i).1)) * x ∈ F := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = span Ω (insert 1 (range y)) := ⟨_, rfl⟩
  have s : ∀ x ∈ insert 1 (range y), x ∈ Y := fun x h => hY ▸ subset_span h
  rw [← hY] at hρ
  have mvpolyPolySumDef_62 : ∀ a b, a ≤ b → Y ^ a ≤ Y ^ b := fun a b l => pow_le_pow_right' (Submodule.one_le.2 (s 1 (.inl rfl))) l
  have mvpolyPolyDef_182 : ∀ S : Finset κ, ∏ i ∈ S, y i ^ (α i).1 ∈ Y ^ (S.card * (m * j)) := fun S => by
    induction S using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]; exact Submodule.one_le.1 le_rfl
    | cons i S hi ih =>
      rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm, pow_add]
      exact Submodule.mul_mem_mul (mvpolyPolySumDef_62 _ _ (Nat.le_of_lt_succ ((α i).2.trans_eq hp)) (pow_mem_pow Y (s _ (.inr ⟨i, rfl⟩)) _)) ih
  intro x hx
  have a := Submodule.mul_mem_mul (pow_mem_pow Y (s x hx) p) (mvpolyPolyDef_182 Finset.univ)
  rw [← pow_add, Finset.card_univ] at a
  have b := Submodule.mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self (R := Ω) ρ) j) (mvpolyPolySumDef_62 _ ((Fintype.card κ + 2) * m * j) (by rw [mul_assoc, add_mul]; omega) a)
  rw [pow_mul, ← mul_pow] at b
  have d := on _ (smul_mem _ c (Submodule.mul_mem_mul (pow_le_pow_left' hρ j b) hη))
  rw [mul_comm, ← lin]
  convert d using 2
  rw [mul_smul_comm]
  congr 1
  ring
omit [Fintype κ] [DecidableEq κ] in
theorem absDef (y : κ → R) {U K : Submodule Ω R} {ρ : R} {e : ℕ} (r : ρ ≠ 0) (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ e ≤ U) (hK : K ≠ ⊥) (n : ℕ) : ∃ η ∈ U ^ n * K, η ≠ 0 := by
  obtain ⟨η, a, b⟩ := (Submodule.ne_bot_iff _).1 hK
  have := hρ (Submodule.mul_mem_mul (mem_span_singleton_self ρ) (pow_mem_pow _ (subset_span (.inl rfl)) e))
  exact ⟨_, Submodule.mul_mem_mul (pow_mem_pow U this n) a, by simp [r, b]⟩
theorem polynomial_rings_eq_lem_6110 {y : κ → R} {D : κ → Derivation Ω R R} (f : ArtinGaloisNs1316 y D) (O : ValuationSubring R) {ρ : R} (h : ∀ x ∈ insert 1 (range y), ρ * x ∈ O) : ArtinGaloisNs1958 D O 1 (ρ ^ (2 * Fintype.card κ)) 1 := by
  have key : ∀ b, ∃ u c : R, u ∈ O ∧ (∀ a, D a u = c * D a (y b)) ∧ O.valuation (ρ ^ 2) ≤ O.valuation c := fun b => by
    by_cases m : y b ∈ O
    · exact ⟨y b, 1, m, fun a => (one_mul _).symm, by
        rw [map_one, O.valuation_le_one_iff]
        exact pow_mem (mul_one ρ ▸ h 1 (.inl rfl)) 2⟩
    · have z0 : y b ≠ 0 := fun e => m (e ▸ zero_mem O)
      refine ⟨(y b)⁻¹, -(y b)⁻¹ ^ 2, (O.mem_or_inv_mem _).resolve_left m, fun a => (D a).leibniz_inv _, ?_⟩
      rw [Valuation.map_neg, map_pow, map_pow, ← mul_inv_cancel_right₀ z0 ρ, map_mul]
      exact pow_le_pow_left' (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h _ (.inr ⟨b, rfl⟩)))) 2
  choose u c hu hc h1 using key
  refine ⟨u, hu, ?_⟩
  have e : IsDerivExistsPred14 D u = ∏ b, c b := by
    rw [IsDerivExistsPred14, ← Matrix.det_diagonal]
    congr 1
    ext a b
    by_cases q : a = b <;> simp [hc, f.dual, q]
  rw [e, pow_one, one_mul, pow_mul, map_pow, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun b _ => h1 b
theorem convexMeasureDef_48 [Finite Λ] {y : κ → R} {D : κ → Derivation Ω R R} (f : ArtinGaloisNs1316 y D) {ρ : R} (r : ρ ≠ 0) (w : Finset R) {N A : ℕ} {h : Λ → Set R} (sum_exists_lem_330 : ∀ i, (h i).Finite)
    (l : ∀ i, ∃ e, span Ω (h i) ≤ span Ω ((w : Set R) ^ N) ^ e * (span Ω {ρ ^ (A + 2 * Fintype.card κ)} * span Ω (insert 1 (range y)) ^ A)) : ∃ S : Set R, S.Finite ∧
    (∀ O, Over Ω O → polynomial_rings_eq_lem_7108 O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1 → ∀ x ∈ S, x ∈ O) ∧ ∀ O : ValuationSubring R, (∀ x ∈ S, x ∈ O) → (∀ x ∈ w, x ∈ O) ∧ ∀ i, ∀ η ∈ h i, ArtinGaloisNs1958 D O 1 η 1 := by
  have r' := pow_ne_zero (2 * Fintype.card κ) r
  refine ⟨w ∪ ((ρ * ·) '' insert 1 (range y) ∪ ⋃ i, (· / ρ ^ (2 * Fintype.card κ)) '' h i), w.finite_toSet.union ((((finite_range y).insert 1).image _).union
    (finite_iUnion fun i => (sum_exists_lem_330 i).image _)), fun O o ⟨a, b⟩ x hx => (O.valuation_le_one_iff _).1 ?_, fun O s => ⟨fun x hx => s x (.inl hx), fun i η m => ?_⟩⟩
  · have a' : ∀ x ∈ (w : Set R), O.valuation x ≤ 1 := fun x hx => (Finset.le_sup (f := O.valuation) hx).trans a
    have y' : ∀ x ∈ insert 1 (range y), O.valuation x ≤ ht y O := by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [(map_one _).trans_le (artin_galois_le_lem_100 y O), val_le_lem_190 y O i]
    rcases hx with hx | ⟨x, hx, rfl⟩ | hx
    · exact a' x hx
    · exact (map_mul _ _ _).trans_le ((mul_le_mul' le_rfl (y' x hx)).trans b)
    · obtain ⟨i, η, m, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨e, l⟩ := l i
      have := core_arithmetic_eq_zero_lem_680.1 (show ArtinGaloisNs1958 D O 0 η _ from
        artin_galois_le_lem_2366 (D := D) (o := o) (submodule_abs_le_lem_44 (span_le.2 fun x hx => core_arithmetic_eq_zero_lem_680.2 (matrixDetDef_36 O (.id R) a' N x hx)) e) (artin_galois_le_lem_2366 (span_le.2 (singleton_subset_iff.2 (core_arithmetic_eq_zero_lem_680.2 le_rfl)))
          (submodule_abs_le_lem_44 (span_le.2 fun x hx => core_arithmetic_eq_zero_lem_680.2 (y' x hx)) A)) (l (subset_span m)))
      rw [map_div₀]
      refine div_le_one_of_le₀ (this.trans ?_) (by simp)
      rw [one_pow, one_pow, one_mul, pow_add, map_mul, map_pow, mul_right_comm, ← mul_pow]
      exact mul_le_of_le_one_left' (pow_le_one' b A)
  · rw [← div_mul_cancel₀ η r']
    exact (polynomial_rings_eq_lem_6110 f O fun x hx => s _ (.inr (.inl ⟨x, hx, rfl⟩))).smul ((mul_one _).trans_le ((O.valuation_le_one_iff _).2 (s _ (.inr (.inr (mem_iUnion.2 ⟨i, η, m, rfl⟩))))))
variable [Algebra k L]
def MatrixLinearNs2280 (D : σ → Derivation k L L) (O : ValuationSubring L) (m : ℕ) (G H : Submodule k L) (g : L) : Prop := ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ m, ∀ g ∈ G, ArtinGaloisNs1958 D O (m * 0) g γ) ∨
  ((∀ g ∈ G, ArtinGaloisNs1958 D O (m * 0) g (O.valuation β ^ m)) ∧ ∀ η ∈ H, ArtinGaloisNs1958 D O (1 * 0 + 1) η (O.valuation β ^ 1)) → ArtinGaloisNs1958 D O (0 + 1) g (O.valuation β)
theorem val_le_of_submodule_lem_8 {D : σ → Derivation k L L} {O : ValuationSubring L} {s N : ℕ} (s0 : 0 < s) (MatrixLinearNs996 : 0 < N) {G H : Submodule k L} {g : L} (d : MatrixLinearNs2280 D O (s * N) G H g) (γ : O.ValueGroup)
    (l : ∀ x ∈ G, ArtinGaloisNs1958 D O 0 x (γ ^ N)) : (∀ β, γ < O.valuation β ^ s → ArtinGaloisNs1958 D O 1 g (O.valuation β)) ∧ (γ ≤ 1 → (∀ η ∈ H, ArtinGaloisNs1958 D O 1 η 1) → ArtinGaloisNs1958 D O 1 g 1) := by
  refine ⟨fun β h => d β ?_ (.inl ⟨γ ^ N, ?_, l⟩), fun h u => ?_⟩
  · rintro rfl
    simp [s0.ne'] at h
  · rw [pow_mul]
    exact pow_lt_pow_left₀ h (by simp) MatrixLinearNs996.ne'
  · have := d 1 one_ne_zero (.inr (by rw [map_one, one_pow, one_pow]; exact ⟨fun x hx => (l x hx).mono (pow_le_one' h N), u⟩))
    rwa [map_one] at this
variable [Algebra Ω L] (t : τ → Ω)
omit [DecidableEq τ] in
theorem matrix_linear_le_lem_412 (D : σ → Derivation k L L) {O : ValuationSubring L} (o : Over k O) (e : ℕ) :
    span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e ≤ submoduleDef_152 D (e * 0) (ht (algebraMap Ω L ∘ t) O ^ e) k o := submodule_abs_le_lem_44 (span_le.2 (by
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [core_arithmetic_eq_zero_lem_680.2 ((map_one _).trans_le (artin_galois_le_lem_100 _ O)), core_arithmetic_eq_zero_lem_680.2 (val_le_lem_190 _ O i)])) e
omit [DecidableEq τ] in
theorem log_height_finrank_eq_lem {O : ValuationSubring L} (o : ∀ i, algebraMap Ω L (t i) ∈ O) (e : ℕ) : ht (algebraMap Ω L ∘ t) O ^ e ≤ 1 :=
  pow_le_one' (val_iff_lem_104 le_rfl fun i => (O.valuation_le_one_iff _).2 (o i)) e
omit [DecidableEq τ] in
theorem submoduleDef_244 {D : σ → Derivation k L L} {O : ValuationSubring L} (o' : Over k O) (o : Over Ω O) (e : ℕ) {S : Set L} {m : ℕ} {γ : O.ValueGroup} (h : ∀ x ∈ S, ArtinGaloisNs1958 D O m x γ) :
    ∀ x ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * span k S, ArtinGaloisNs1958 D O m x γ := fun x hx => by
  have : ArtinGaloisNs1958 D O (e * 0 + m) x _ := artin_galois_le_lem_2366 (matrix_linear_le_lem_412 t D o' e) (span_le.2 h) hx
  rw [mul_zero, zero_add] at this
  exact this.mono (mul_le_of_le_one_left' (log_height_finrank_eq_lem t (fun _ => o _) e))
variable [Fintype I] (ι : I → R →ₐ[Ω] L)
variable (k) in
def core_arithmetic_ne_zero_lem_632 (S : Set R) : Submodule k L := span k ((fun f : I → R => ∏ i, ι i (f i)) '' {f | ∀ i, f i ∈ S})
theorem prod_eq_lem_216 {S : Set R} (f : S.Finite) : (core_arithmetic_ne_zero_lem_632 k ι S).FG := fg_span ((Set.Finite.pi' fun _ => f).image _)
theorem submodule_prod_eq_lem [Algebra k Ω] [IsScalarTower k Ω L] (S : Set R) : span Ω (core_arithmetic_ne_zero_lem_632 k ι S : Set L) = ∏ i, (span Ω S).map (ι i).toLinearMap := by
  simp only [Submodule.map_span]
  rw [core_arithmetic_ne_zero_lem_632, span_span_of_tower, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  exact ⟨c, q, (Finset.prod_congr rfl fun i _ => r i).trans e⟩
variable [DecidableEq I] {t ι} {y : κ → R} {s N : ℕ} {b₀ : Finset Ω} {w a b : Finset R}
theorem submoduleDef_162 {D : κ → Derivation Ω R R} {D₂ : τ ⊕ I × κ → Derivation k L L} (un : ∀ D', ArtinGaloisNs1316 (k := k) (Z t y ι) D' → D' = D₂)
    (card_prod_le_lem_40 : ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, ArtinGaloisNs1958 D (O.comap (ι i : R →+* L)) m (g i) ((O.comap (ι i : R →+* L)).valuation (a i))) →
      ArtinGaloisNs1958 D₂ O m (∏ i, ι i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, ι i (a i)))) (s0 : 0 < s) (MatrixLinearNs996 : 0 < N) (hb : ∀ i, t i ∈ b₀) {h : Set R}
    (hq : ∀ i (O : ValuationSubring L), (∀ c ∈ b₀, algebraMap Ω L c ∈ O) → polynomial_rings_eq_lem_7108 O (b.image (ι i)) ≤ polynomial_rings_eq_lem_7108 O (a.image (ι i)) → (∀ x ∈ w, ι i x ∈ O) ∧ ∀ η ∈ h, ArtinGaloisNs1958 D (O.comap (ι i : R →+* L)) 1 η 1)
    {g : L} (d : ∀ O, MatrixLinearRingNs4 k O → MatrixLinearNs2280 D₂ O (s * N) (core_arithmetic_ne_zero_lem_632 k ι ((w : Set R) ^ N) * span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (s * N))) (core_arithmetic_ne_zero_lem_632 k ι h) g) :
    IsSubmoduleCardProdLePred k t y ι s b₀ w a b g := fun D' f O o => by
  rw [un D' f]
  have l : core_arithmetic_ne_zero_lem_632 k ι ((w : Set R) ^ N) ≤ submoduleDef_152 D₂ 0 ((∏ i, polynomial_rings_eq_lem_7108 O (w.image (ι i))) ^ N) k o.2 := span_le.2 (by
    rintro _ ⟨f, hf, rfl⟩
    refine core_arithmetic_eq_zero_lem_680.2 ?_
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ => matrixDetDef_36 O (ι i : R →* L) (fun x hx => Finset.le_sup (f := O.valuation) (Finset.mem_image_of_mem (ι i) hx)) N _ (hf i))
  have := val_le_of_submodule_lem_8 s0 MatrixLinearNs996 (d O o) (ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, polynomial_rings_eq_lem_7108 O (w.image (ι i))) fun x hx =>
    ArtinGaloisNs1958.mono (artin_galois_le_lem_2366 l (matrix_linear_le_lem_412 t D₂ o.2 _) hx) (by rw [mul_pow, ← pow_mul, mul_assoc, mul_comm])
  refine ⟨this.1, fun q => ?_⟩
  have u := log_height_finrank_eq_lem t fun i => q.1 _ (hb i)
  refine this.2 (mul_le_one' (u _) (Finset.prod_le_one fun i _ => Finset.sup_le fun x hx => ?_)) (show core_arithmetic_ne_zero_lem_632 k ι h ≤ submoduleDef_152 D₂ 1 1 k o.2 from span_le.2 ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact (O.valuation_le_one_iff _).2 ((hq i O q.1 (q.2 i)).1 z hz)
  · rintro _ ⟨f, hf, rfl⟩
    exact (card_prod_le_lem_40 O 1 f 1 fun i => ((hq i O q.1 (q.2 i)).2 _ (hf i)).mono (map_one _).ge).mono (mul_le_one' (u _) (by simp))
theorem matrix_linear_mem_of_submodule_lem_220 {M : Λ → Submodule k L} (h : ∀ i, ∀ g ∈ M i, IsSubmoduleCardProdLePred k t y ι s b₀ w a b g) : ∀ g ∈ ⨆ i, M i, IsSubmoduleCardProdLePred k t y ι s b₀ w a b g := fun _ hg D f O o =>
  ⟨fun β l => (iSup_le (a := submoduleDef_152 D 1 _ k o.2) fun i x hx => (h i x hx D f O o).1 β l) hg, fun l => (iSup_le (a := submoduleDef_152 D 1 _ k o.2) fun i x hx => (h i x hx D f O o).2 l) hg⟩
end MatrixLinearNs800.PolynomialRingsNs886
