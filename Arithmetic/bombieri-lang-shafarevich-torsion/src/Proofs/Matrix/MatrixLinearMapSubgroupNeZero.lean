import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.General.AuxModule9

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem AuxNs3983.aux_decl_258 (X : AuxNs3983 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : aux_sym_4990 W) {ι : Type} [Fintype ι]
    {φ : ι → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      aux_sym_5201 X.Ω (aux_sym_152 (φ i a)) = N *ᵥ aux_sym_5201 W (aux_sym_152 a)) (isometry : ∀ a b, ∑ i, aux_sym_4960 (φ i a) (φ i b) = aux_sym_4960 a b)
    {L : AddSubgroup (aux_sym_9092 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (aux_sym_9092 (Fin h) ⧸ L)} (h_step_52826 : ∀ a a' : aux_sym_9092 (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : aux_sym_9092 (Fin g)) = (l • φ i a' : aux_sym_9092 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', AuxNs3684 u n a a' → AuxNs3684 u n b b' → σ.1 (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', AuxNs3529 W L (r ^ 2) F ∧ AuxNs3529 W L (r ^ 2) F' ∧ AuxNs2310 σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have aux_sym_8187 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : AuxNs3684 u ((∏ i, n i) * l) a a') (i) :
      AuxNs3684 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine AuxNs3684.aux_sym_339 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [AuxNs3684, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_step_52826 _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using aux_sym_8187 n n₀ 1 ha i) (by simpa using aux_sym_8187 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (aux_eq_zero_lem_960 X.aux_sym_5808 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (AuxNs4764.aux_lem_29426 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.aux_lem_10226 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := AuxNs3684.aux_sym_339 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [AuxNs3684, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => eq_of_linear_map_lem_2 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    aux_lem_32952.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, aux_eq_lem_2617]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [aux_eq_lem_8131, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : AuxNs3529 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      AuxNs3529 W L ((r * (m * l)) ^ 2) fun a => ∏ i, aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 x) G (T i a) := by
    have small := AuxNs3529.aux_decl_183 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.aux_sym_5808
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_21247 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, aux_eq_lem_8131, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨aux_sym_8435.aux_decl_100 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.aux_sym_5808) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => aux_lem_32952.induction_on (p := fun x => aux_sym_5201 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ aux_sym_5201 W x) x (isClosed_eq (by unfold aux_sym_5201 aux_sym_822; fun_prop) (by unfold aux_sym_5201 aux_sym_822; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072) _ _)
    rw [aux_sym_79, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (ne_zero_of_complex_lem_37 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => aux_lem_28954 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (aux_sym_8187 n n₀ _ ha i)

end AuxNs4304
