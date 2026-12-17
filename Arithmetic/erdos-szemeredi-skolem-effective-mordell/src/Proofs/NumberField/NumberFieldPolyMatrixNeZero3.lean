import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup
import Proofs.NumberField.NumberFieldValuationPadicLt

namespace aux_sym_1701.AuxNs4764

open Complex AuxNs2092 AuxNs2092.K AuxNs1944 Polynomial Matrix

theorem aux_sym_8326 {q : ℕ} [Fact q.Prime] (ε : aux_sym_4014 →+* PadicAlgCl q) (K : AuxStruct297) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K aux_sym_4014)
  obtain ⟨π, hπ⟩ := (AuxNs5077.aux_decl_50 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((AuxNs5077.aux_decl_50 j).valuation K w), ?_⟩⟩
  · rw [← AuxNs5077.norm_iff_lem_20, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact AuxNs5077.norm_log_eq_of_exp_lem j hπ hw

section
variable {n : Type}

theorem aux_iff_lem_550 {a : aux_sym_9092 n} : a ∈ AuxStruct291 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem aux_injective_lem_41 : Function.Injective (aux_sym_1701.aux_sym_152 : aux_sym_9092 n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem aux_iff_lem_1106 {a : aux_sym_9092 n} : a ∈ AuxStruct291 n ↔ ∃ l, aux_sym_1701.aux_sym_152 a = aux_sym_5846 l :=
  aux_iff_lem_550.trans (exists_congr fun l => by
    rw [← aux_injective_lem_41.eq_iff]
    exact Eq.congr_right (by ext <;> simp [aux_sym_1701.aux_sym_152, aux_sym_5846]))

theorem aux_eq_lem_13947 {x : V n} (h : IsRat x) : ∃ a, aux_sym_1701.aux_sym_152 a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [aux_sym_1701.aux_sym_152, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [aux_sym_1701.aux_sym_152, ← this, m0]

variable [Fintype n]

theorem aux_lem_29426 (a : aux_sym_9092 n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ AuxStruct291 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem aux_eq_lem_15078 {a b : aux_sym_9092 n} (ha : a ∈ AuxStruct291 n) (hb : b ∈ AuxStruct291 n) :
    ∃ s t : ℤ, aux_sym_4960 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := aux_iff_lem_550.1 ha
  obtain ⟨y, rfl⟩ := aux_iff_lem_550.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [aux_sym_4960, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end aux_sym_1701.AuxNs4764
