import Proofs.Padic.PadicMatrixTrace
import Proofs.Padic.PadicMatrixDet9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.aux_sym_2197
open Matrix aux_sym_6671.L aux_sym_3199
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem eq_of_matrix_lem_820 (x : Matrix ι ι ℚ) : aux_sym_4055 ℚ x = x := by ext; simp
theorem aux_sym_6451 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : aux_sym_574 B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := d.aux_sym_2279
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← aux_sym_2634, mul_assoc, e, mul_zero]
  obtain ⟨w, aux_sym_3055, -, aux_sym_9490⟩ := aux_sym_9911 (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.aux_sym_10091 (K := ℂ)).aux_sym_364 t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact of_complex_lem_401 ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 aux_sym_2634, ← mul_assoc, ← sub_eq_zero.1 (c _ aux_sym_9490), one_mul]
  exact ⟨w, aux_sym_3055, aux_sym_7014, aux_sym_619, aux_sym_2634⟩

end
theorem mem_of_padic_lem (h : AuxStruct77 y U ρ τ i m M) (n : ¬l ∣ m) {x : aux_sym_3583 D.n ℚ_[l]} (a : x ∈ AuxNs4682 U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    aux_sym_6249 ρ _ x ∈ padicMatrixSubringDef l := by
  have := aux_lem_8408 (Subring.mem_comap.1 (mem_of_prime_lem_34 n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem aux_decl_228 (c : aux_sym_8668 y U ρ i) {b} (m : b ∈ aux_sym_4879 U ρ i) : aux_sym_4055 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * aux_sym_4055 _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem aux_sym_10462 (c : aux_sym_8668 y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ AuxNs4682 U ℚ_[l], ((∀ j, x j ∈ aux_sym_5249 l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    aux_sym_4055 ℚ_[l] (c.ρ' x) = (c.V l).1 * aux_sym_6249 ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.aux_sym_10462 l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => aux_sym_5080 (c.int l).2.2 h, ?_⟩
  rw [(c.aux_sym_10462 l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (aux_eq_lem_6151 _ _ x).symm
theorem aux_sym_1126 (c : aux_sym_8668 y U ρ i) {b} (m : b ∈ aux_sym_4879 U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := aux_lem_30062 (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := aux_sym_10462 (l := 2) c p
  have : aux_sym_4055 ℚ_[2] b * aux_sym_6249 ρ _ z = aux_sym_6249 ρ _ z * aux_sym_4055 ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (aux_sym_4055 ℚ_[2] b) ∘ₗ aux_sym_6249 ρ _) (g := LinearMap.mulRight _ (aux_sym_4055 ℚ_[2] b) ∘ₗ aux_sym_6249 ρ _)
    (Set.forall_mem_image.2 fun x p => show aux_sym_4055 ℚ_[2] b * aux_sym_6249 ρ _ _ = aux_sym_6249 ρ _ _ * aux_sym_4055 ℚ_[2] b by
      rw [aux_eq_lem_6151]
      exact (map_mul (aux_sym_4055 ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), aux_decl_228 c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (aux_sym_4055 _ b), this, mul_assoc])
theorem aux_sym_5381 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6612 : auxDef_6514) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    aux_sym_8586 y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (aux_sym_6612 D g U ρ y τ h x e).1⟩, m⟩

theorem aux_sym_267 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6612 : auxDef_6514) (h : AuxStruct77 y U ρ τ i m M) (n : ¬l ∣ m) (c : aux_sym_8668 y U ρ i) : aux_sym_8586 y U (aux_sym_5249 l) c.ρ' :=
  aux_sym_5381 l1 aux_sym_6612 c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := aux_sym_10462 (l := l) c e
    show aux_sym_4055 ℚ_[l] _ ∈ padicMatrixSubringDef l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (mem_of_padic_lem h n a (b o))) (c.int l).1.2
theorem aux_sym_2837 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6612 : auxDef_6514) (h : AuxStruct77 y U ρ τ i m M) (n : ¬l ∣ m) : aux_sym_8586 y U (aux_sym_5249 l) ρ := aux_sym_5381 l1 aux_sym_6612 h.un.re fun x e o =>
  (congrArg (· ∈ padicMatrixSubringDef l) (aux_eq_lem_6151 ρ _ x)).mp (mem_of_padic_lem h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem aux_sym_490 (c : aux_sym_8668 y U ρ i) {b} (e : b ∈ aux_sym_4879 U ρ i) (o : b ∈ (aux_sym_5249 l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (aux_sym_5249 l).matrix := by
  show aux_sym_4055 ℚ_[l] _ ∈ padicMatrixSubringDef l
  rw [aux_decl_228 c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem aux_decl_187 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (l1 : aux_sym_9078.AuxNs382) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) : auxDef_144 := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨aux_sym_6769 D.n (Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + Fintype.card (aux_sym_6975 g) ^ 2 * (Fintype.card (aux_sym_6975 g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((aux_sym_9261 D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h aux_sym_9054 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ aux_sym_5249 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    mem_of_prime_lem_34 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @aux_sym_8482 (aux_sym_6975 g) _ _ D y U (aux_sym_5249 l) (fun c => aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2) aux_sym_10256 aux_sym_5655 h.un.re.1 N aux_sym_9054 (mem_of_prime_lem_34 fun d => n (d.mul_left _))
    (aux_lem_15790 _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (aux_sym_2837 l1 aux_sym_6612 h nm) (aux_sym_2837 l1 aux_sym_6612 h nm)
  obtain ⟨π, q⟩ := hf (aux_sym_267 l1 aux_sym_6612 h nm c₁) (aux_sym_267 l1 aux_sym_6612 h nm c₂)
  obtain ⟨b, b', d, bi⟩ := aux_sym_288 (Γ := aux_sym_5249 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).aux_sym_6050 p
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_6451 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q T
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_181 d aux_sym_2416 aux_sym_9490 aux_sym_4648 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => aux_sym_2616 _ _ (aux_sym_1492 x e) (fun a o => aux_sym_1126 c₁ o e) fun a o => aux_sym_1126 c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (aux_sym_4257 ψ k.1)⟩, ?_⟩
  have t : T ∈ (aux_sym_5249 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (aux_sym_5249 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (aux_sym_5249 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (aux_sym_490 c₂ (d.m' j).1 (bi j).1) (aux_sym_1323 t))
      (aux_sym_490 c₁ (Subalgebra.mul_mem _ (d.m' j).2 aux_sym_2416) (Subring.mul_mem _ (bi j).2 aux_sym_3055))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end aux_sym_6671.aux_sym_4958.aux_sym_2197
