import Proofs.Matrix.MatrixComplex8
import Proofs.Prime.PrimeCoprimeEq2

namespace AuxNs4304.AuxNs98.AuxNs962

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs AuxNs3983

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem of_matrix_complex_lem_124 {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (aux_sym_9092 (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : AuxNs3529 Ω Λ q F) (c : ℂ) : AuxNs3529 Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem of_ring_hom_prime_lem_9 (red : AuxNs1426) {X : AuxNs3983 g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, AuxNs3529 X.Ω X.lattice (N ^ 2) (matrixComplexDef_182 N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : aux_sym_4014 →+* ℂ} {ι : aux_sym_4014 →+* PadicAlgCl p} {σ : Γ} {γ : RingAut aux_sym_4014}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : ringHomPrimeNormDef_7 ι 1 γ) {y : aux_sym_6119 (Fin g) 8 → aux_sym_4014}
    (hy : AuxNs352 e y (aux_sym_1156 8 X.Ω)) (aux_sym_5807 : ringHomPrimeNormDef_4 ι y) (aux_sym_10934 : X.AuxNs5301 σ (matrixComplexDef_182 N X.Ω)) :
    X.auxDef_9319 σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := aux_sym_10934
  intro n P hn hP
  refine aux_eq_lem_9898 (fun m m₀ P => aux_eq_lem_102 _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.aux_lem_10226 σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : aux_sym_9092 (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := AuxNs3684.aux_sym_339 (by positivity) (one_dvd _) mv
    rwa [AuxNs3684, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.aux_mem_lem_30 (by positivity) ht
  have val (b) : σ.1 (matrixComplexDef_182 N X.Ω b (aux_sym_152 t)) = d * matrixComplexDef_182 N X.Ω b (aux_sym_152 t') := by
    simpa using aux_eq_lem_2603 (of_matrix_complex_lem_124 (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (matrixComplexDef_182 4 X.Ω · (aux_sym_152 (c • t))) = d • (matrixComplexDef_182 4 X.Ω · (aux_sym_152 (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, aux_eq_lem_14763, eq_of_matrix_complex_lem_273 c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ AuxStruct291 (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.aux_sym_5808 p₂ hy aux_sym_5807
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end AuxNs4304.AuxNs98.AuxNs962
