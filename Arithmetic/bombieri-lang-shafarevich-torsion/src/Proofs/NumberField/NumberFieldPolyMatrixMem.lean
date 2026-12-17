import Proofs.NumberField.NumberFieldPolyMatrixNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix5

namespace AuxNs4304

open Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_4240 aux_sym_4240.K

variable {L : AuxStruct297} [NumberField L] {e : aux_sym_4014 →+* ℂ} {E : ℚ → aux_sym_4014} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : aux_sym_4014 →+* PadicAlgCl p} {a₀ : aux_sym_9092 (Fin g)}

omit [NumberField L] in
theorem AuxNs234.aux_lem_190 (h : AuxNs234 ι X.θ a₀) (t : p ≠ 3) {a a' : aux_sym_9092 (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ AuxStruct291 _) {κ : aux_sym_4014} (k : ∀ b, ‖ι (aux_sym_10744 9 E X.θ a b - κ * aux_sym_10744 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ AuxStruct291 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_57 (aux_lem_29175 X.aux_sym_5355) s).le⟩
  let ϑ (c : aux_sym_9092 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have aux_sym_2332 : AuxNs5024 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    AuxNs5024.aux_lem_51 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.aux_sym_7835.aux_sym_2332 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : AuxNs2836 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : AuxNs5902 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.aux_sym_5355.ex, AuxNs2092.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : aux_sym_9092 (Fin g) → aux_sym_6119 (Fin g) 9 → R,
      (∀ c b, aux_sym_10744 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, aux_sym_10744 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (aux_sym_4960 (aux_sym_9366 b) (9 • c)) * ϑ (9 • c + aux_sym_9366 b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [aux_sym_10744, hθ (9 • c + aux_sym_9366 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have aux_sym_3679 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : aux_sym_2950.T.MvpolyEvalProdStruct2 3 (aux_sym_10744 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := aux_sym_2950.T.aux_lem_13437 aux_sym_2332 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (aux_sym_3679 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := aux_sym_2950.T.MvpolyMatrixNs21.aux_eq_lem_13525 law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (aux_sym_3679 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact aux_sym_2950.T.mem_of_prime_lem_83 aux_sym_2332 Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem aux_eq_lem_4076 {τ : AuxNs181 L} (f : aux_decl_496 X.Φ τ (2 * 9 ^ 2)) {a a' : aux_sym_9092 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : aux_sym_4014, ∀ b, τ.1 (aux_sym_10744 9 E X.θ a b) = c * aux_sym_10744 9 E X.θ a' b := by
  have h := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, aux_sym_2424, u₃⟩ := aux_eq_lem_14462 X.aux_sym_7835 τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ AuxStruct291 _ := aux_mem_lem_679 (dvd_mul_left _ _) hm
  have w := aux_sym_2950.T.MvpolyMatrixNs21.aux_eq_lem_9838 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((aux_sym_2424 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := MvpolyMatrixNs4.aux_mem_lem_1292 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_24 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • aux_sym_9366 b ∈ AuxStruct291 _ := aux_mem_lem_679 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ AuxStruct291 _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.aux_sym_5201 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (aux_sym_4960 (aux_sym_9366 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, LinearMap.add_apply]
  linear_combination MvpolyMatrixNs4.aux_eq_lem_6906 y (9 • U a)

theorem AuxNs234.aux_decl_496 (h : AuxNs234 ι X.θ a₀) (t : p ≠ 3) {τ : AuxNs181 L} (f : ringHomPrimeNormDef_7 ι 1 τ.1) (fx : aux_decl_496 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : aux_decl_496 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := aux_eq_lem_4076 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.aux_lem_190 t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (aux_sym_10744 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, aux_sym_10744, map_mul, norm_mul, norm_eq_lem_57 (aux_lem_29175 X.aux_sym_5355), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem aux_lem_17683 {τ : AuxNs181 L} {A : ℕ} (hA : A ≠ 0) (h₁ : aux_sym_9917.aux_decl_496 X.Φ τ A)
    (h₂ : ∀ j, aux_sym_9917.aux_decl_496 X.Φ τ (3 ^ j)) (j : ℕ) : aux_sym_9917.aux_decl_496 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem aux_lem_28653 (t : p ≠ 3) (u : ∀ τ : AuxNs181 L, ringHomPrimeNormDef_7 ι 1 τ.1 → ∀ j, aux_sym_9917.aux_decl_496 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ AuxStruct291 _ ∧ AuxNs234 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, aux_sym_4537⟩ := (of_ring_hom_lem_226 (X.aux_sym_7835.aux_sym_2332 3 (by decide)) ι).aux_decl_429 (by decide)
    (norm_eq_of_prime_lem_11 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (of_ring_hom_complex_lem_10 X.aux_sym_5355.sg (by decide) e X.aux_sym_5355.aux_sym_5344 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := number_field_le_lem_7 X.aux_sym_7835 (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := AuxNs4764.aux_sym_8326 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := AuxNs5077.aux_decl_929 K p ι (X.θ a) fun σ hσ =>
        aux_eq_lem_5400 X.aux_sym_7835 (g := aux_sym_81 le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact aux_lem_17683 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (aux_sym_4537 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end AuxNs4304
