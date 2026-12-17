module
public import Proofs.WittVector.WittDerivationMvpolyEq9
public import Foundations.WittVector.WittMvpolyPoly10

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem aux_lem_13604 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p (Fin d) S)
    (Q : AuxStruct4 K (fun _ : Fin d => m + 1)) :
    aux_sym_6310.ev K z (rename (fun v : aux_sym_384 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem aux_lem_1187 {d : ℕ} {P : MvPolynomial (aux_sym_6310.V d) K}
    (hP : P ∈ supported K {v : aux_sym_6310.V d | v.2 ≤ m}) :
    ∃ Q : AuxStruct4 K (fun _ : Fin d => m + 1),
      rename (fun v : aux_sym_384 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v aux_sym_6589 => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP aux_sym_6589)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem poly_of_witt_mvpoly_lem {P : MvPolynomial (aux_sym_6310.V 2) K} (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      aux_sym_6310.ev K (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, aux_sym_2075⟩ := aux_sym_6310.aux_lem_24541 (0 : k)
  simp only [map_zero, sub_zero] at hΦ aux_sym_2075
  refine aux_sym_2075 _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (aux_sym_6310.ev K _ P) ∈ _
  rw [aux_sym_6310.aux_eq_lem_16167]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have h_step_39144 (a) : aux_sym_6310.aux_sym_3264 Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have h_step_20299 (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have aux_sym_2202 : (fun i => W ((aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] + ε) i)) = aux_sym_6310.aux_sym_47 (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + aux_sym_6310.aux_sym_47 B (fun i => W (ε i)) i) := by
    rw [aux_sym_6310.aux_eq_lem_4112, aux_sym_6310.aux_sym_2966, hB, aux_sym_6310.aux_sym_324]
    funext i
    rw [Pi.add_apply, map_add, hW, aux_sym_6310.aux_lem_148]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := aux_sym_6310.WittMvpolyNs23.aux_sym_110 (Z := W u) (S := ![W u', W l]) (η := aux_sym_6310.aux_sym_47 B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (h_step_39144 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact h_step_39144 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => aux_sym_6310.aux_sym_3264.aux_sym_47 hk B (fun i j _ => h_step_20299 i j) i) (by rwa [hsum])
  rw [hsum, ← aux_sym_2202] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) I

theorem poly_of_witt_matrix_lem [Infinite k] {Q : AuxStruct4 K (fun _ : Fin 2 => m + 1)}
    (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T (rename (fun v : aux_sym_384 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : aux_sym_87 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : aux_sym_384 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l])).toRingHom (aux_sym_1175 p _ K Q)).coeff I := by
    rw [coeff_map, aux_eq_lem_4613]
    rfl
  rw [← hwt, hG]
  refine aux_sym_6310.coeff_finsupp_of_mvpoly_lem_2 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : aux_sym_3628 p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_step_56105 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have h_step_12338 (J : aux_sym_87 (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := poly_of_witt_mvpoly_lem hP b hB he hu hu' hl h_step_56105
  rw [aux_lem_13604, aux_decl_174 _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [h_step_12338]
  all_goals rfl

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445
