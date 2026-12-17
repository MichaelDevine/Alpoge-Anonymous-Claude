module
public import Proofs.WittVector.WittMvpolyLinearMapEq
public import Foundations.WittVector.WittMvpolyPoly5

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem aux_lem_13604 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p (Fin d) S)
    (Q : AuxStruct4 K (fun _ : Fin d => m + 1)) :
    aux_sym_6310.ev K z (rename (fun v : aux_sym_384 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [aux_sym_6310.ev, aeval_rename]
  rfl

theorem aux_lem_1187 {d : ℕ} {P : MvPolynomial (aux_sym_6310.V d) K} (hP : P ∈ supported K {v : aux_sym_6310.V d | v.2 ≤ m}) :
    ∃ Q : AuxStruct4 K (fun _ : Fin d => m + 1), rename (fun v : aux_sym_384 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v aux_sym_6589 => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP aux_sym_6589
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem poly_of_witt_mvpoly_lem {P : MvPolynomial (aux_sym_6310.V 2) K} (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ aux_sym_6310.ev K (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aux_sym_8159, hunit, hdvd⟩ := aux_sym_6310.aux_lem_24541 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aux_sym_8159 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have h_step_16388 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_step_39144 : ∀ a, aux_sym_6310.aux_sym_3264 Φ 0 m (W a) := fun a j _ => by rw [h_step_16388, zero_mul]; exact aux_sym_8159 _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have aux_sym_2202 : (fun i => W ((aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] + ε) i)) = aux_sym_6310.aux_sym_47 (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + aux_sym_6310.aux_sym_47 B (fun i => W (ε i)) i) := by
    rw [aux_sym_6310.aux_eq_lem_4112, aux_sym_6310.aux_sym_2966, hB, aux_sym_6310.aux_sym_324]
    funext i
    rw [Pi.add_apply, map_add, hW, aux_sym_6310.aux_lem_148]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := aux_sym_6310.WittMvpolyNs23.aux_sym_110 (Z := W u) (S := ![W u', W l]) (η := aux_sym_6310.aux_sym_47 B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (h_step_39144 u) (by rw [h_step_16388, hu])
    (fun i => by fin_cases i <;> exact h_step_39144 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => aux_sym_6310.aux_sym_3264.aux_sym_47 hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← aux_sym_2202] at key
    have := aux_sym_6310.aux_eq_lem_16167 φ (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [h_step_16388, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aux_sym_8159 c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : aux_sym_87 dep) : ℕ := Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) I

theorem poly_of_witt_matrix_lem [Infinite k] {Q : AuxStruct4 K (fun _ : Fin 2 => m + 1)}
    (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T (rename (fun v : aux_sym_384 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : aux_sym_87 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : aux_sym_3628 p (Fin 2) k[X] := aux_sym_6310.aux_sym_47 (B' b) ![u ^ e * u', l] with hx
  set w : aux_sym_384 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (aux_sym_1175 p _ K Q)).coeff I := by
    rw [coeff_map, aux_eq_lem_4613]; rfl
  rw [hG]
  refine aux_sym_6310.coeff_finsupp_of_mvpoly_lem_2 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : aux_sym_3628 p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_step_21398 : ∀ v : aux_sym_384 (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := poly_of_witt_mvpoly_lem hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [aux_lem_13604, aux_decl_174 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [h_step_21398]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445
