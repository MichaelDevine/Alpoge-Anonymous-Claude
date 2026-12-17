import Proofs.Padic.PadicMatrixSubmodule11
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_6424
open Matrix Set aux_sym_6671.aux_sym_5566.aux_sym_5531 Filter Topology
open IsNilpotent (exp)
open E (aux_sym_3254 aux_sym_7106 aux_sym_274)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : aux_sym_1473 n K} {B B' g ω ε T : aux_sym_5046 n K} {h s y : aux_sym_3583 n K}
theorem aux_decl_33 {κ : Type} {W : κ → Submodule K (aux_sym_3583 n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : aux_sym_5046 n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (aux_sym_3583 n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (aux_sym_3583 n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem aux_sym_3327 (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * aux_sym_9322 K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, aux_sym_9322, aux_eq_lem_11262, mulVec_smul]⟩
theorem aux_sym_4952.aux_sym_5505 (t : aux_sym_4952 T) : ∃ B B' c, B * B' = 1 ∧ B * aux_sym_9322 K c = T * B :=
  let ⟨B, B', e, k⟩ := aux_decl_33 t; let ⟨c, f⟩ := aux_sym_3327 fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem aux_sym_4952.gen (t : aux_sym_4952 T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.aux_sym_5505
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, aux_sym_9322, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases aux_sym_6643 : w = 0
  · exact ⟨0, by simp [aux_sym_6643]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 aux_sym_6643
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, aux_iff_lem_1392.1 (show w ∈ aux_sym_8288 K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem AuxStruct291.aux_eq_lem_8739 (l : AuxStruct291 A) (h : aux_sym_3583 n K) : ∃ B B' : aux_sym_5046 n K, B * B' = 1 ∧ ∀ s, aux_sym_4881 A h s → ∃ c, B * aux_sym_9322 K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := aux_decl_33 (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // aux_sym_4881 A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.aux_sym_1028 _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => aux_sym_3327 fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def aux_sym_4629 (e : B * B' = 1) : aux_sym_5046 n K →+* aux_sym_5046 n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem aux_eq_lem_15606 (g) : aux_sym_4629 e g = B' * g * B := rfl
theorem aux_eq_lem_3837 (g y) : aux_sym_4629 e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [aux_eq_lem_15606, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem aux_eq_lem_9440 {e' : B' * B = 1} (g) : aux_sym_4629 e' (aux_sym_4629 e g) = g := by rw [aux_eq_lem_15606, aux_eq_lem_15606, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem aux_decl_16 (y : aux_sym_3583 n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem aux_sym_625 (x : aux_sym_3583 n K) : ∃ y, x = B' *ᵥ y := ⟨_, (aux_decl_16 (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : aux_sym_3583 n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← aux_decl_16 e y, z, aux_decl_16 e]
theorem aux_lem_31333 (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def aux_sym_3505 : Prop := ∀ y, A' (B' *ᵥ y) = aux_sym_4629 e (A y)
theorem aux_exists_lem_231 (A : aux_sym_1473 n K) : ∃ A', aux_sym_3505 A A' e := ⟨aux_sym_3102 B' (aux_sym_6506 B (aux_sym_8069 B A)), fun y => by rw [aux_eq_lem_13556, aux_eq_lem_5436, aux_eq_lem_1398, aux_decl_16 e, aux_eq_lem_15606, mul_assoc]⟩
variable {e} (ρ : aux_sym_3505 A A' e)
include ρ
theorem aux_sym_3505.symm (e' : B' * B = 1) : aux_sym_3505 A' A e' := fun x => by rw [← aux_decl_16 e' x, ρ, aux_eq_lem_9440, aux_decl_16 e']
theorem aux_sym_3505.aux_sym_41 (a : aux_sym_10576 A g) : aux_sym_10576 A' (aux_sym_4629 e g) := fun x => by
  obtain ⟨y, rfl⟩ := aux_sym_625 e x; rw [aux_eq_lem_3837, ρ, ρ, ← map_mul, ← map_mul, a]
theorem aux_sym_3505.aux_decl_138 (a : ω ∈ aux_sym_2554 A) : aux_sym_4629 e ω ∈ aux_sym_2554 A' := aux_sym_3892.2 fun x => by
  obtain ⟨y, rfl⟩ := aux_sym_625 e x; rw [ρ, ← map_mul, ← map_mul, aux_sym_3892.1 a]
theorem aux_sym_3505.aux_decl_78 (a : g ∈ aux_sym_3340 A ε) : aux_sym_4629 e g ∈ aux_sym_3340 A' (aux_sym_4629 e ε) := ⟨of_exp_lem_3 (P := fun g => aux_sym_4629 e g ∈ aux_sym_2916 A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (aux_sym_4629 e), ← map_sub, ← map_mul, a.2]⟩
theorem aux_sym_3505.aux_sym_7356 (a : aux_sym_4881 A h s) : aux_sym_4881 A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.aux_sym_5505
  refine ⟨aux_lem_2422 (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, aux_eq_lem_15606, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := aux_sym_625 e x
  rw [ρ, aux_eq_lem_3837] at z ⊢
  rw [a.2 y (aux_lem_31333 e z), mulVec_zero]
theorem aux_sym_3505.la (l : AuxStruct291 A) : AuxStruct291 A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := aux_sym_625 e x
  · obtain ⟨y, rfl⟩ := aux_sym_625 e y; rw [ρ, ρ, aux_eq_lem_3837, aux_eq_lem_3837, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := aux_sym_625 e y; rw [ρ, aux_eq_lem_3837, ρ, ρ, l.aux_sym_1028, map_sub (aux_sym_4629 e), map_mul (aux_sym_4629 e), map_mul (aux_sym_4629 e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (aux_sym_4629 e), aux_eq_lem_15606, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem aux_lem_31827 {Λ : MatrixSumStruct n} (a : ∀ α : aux_sym_5046 n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ aux_sym_2554 (L.aux_sym_5248 Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.aux_sym_5248 Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.aux_eq_lem_15803]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (aux_sym_6188 (e ▸ aux_sym_3892.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem aux_lem_2525 (ex : aux_sym_10278.expISupDef) (fx : auxDef_2040) {A : aux_sym_1473 n ℚ_[p]} {ε : aux_sym_5046 n ℚ_[p]} {h : aux_sym_3583 n ℚ_[p]} (l : AuxStruct291 A) (t : aux_sym_4952 (A h)) (aux_sym_5619 : ε ∈ aux_sym_2554 A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (aux_sym_4696 : ∀ ω ∈ aux_sym_2554 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (aux_sym_9828 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ aux_sym_2554 A, ∃ s, aux_sym_4881 A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (aux_sym_5046 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, aux_sym_10576 A g.1 ∧ ∀ ω ∈ aux_sym_2554 A, Commute ω g.1)
    (g2 : ∀ g : (aux_sym_5046 n ℚ_[p])ˣ, g.1 ∈ aux_sym_3340 A ε → g ∈ G) (aux_sym_8244 : ∀ g ∈ G, aux_sym_8252 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, aux_sym_8252 R g.1) → ∃ x ∈ aux_sym_3340 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, aux_sym_8252 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.aux_eq_lem_8739 h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := aux_exists_lem_231 e A
  have ρ' := ρ.symm e'
  have aux_sym_9439 : ∀ s, aux_sym_4881 A h s → ∃ c, A' (B' *ᵥ s) = aux_sym_9322 _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, aux_eq_lem_15606, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := aux_sym_9439 h ⟨t, fun _ => id⟩
  have σ : aux_sym_5458 A' (aux_sym_4629 e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.aux_decl_138 aux_sym_5619, by rw [← map_mul, idem], by rw [aux_eq_lem_3837, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := aux_sym_625 e y
    · rw [← aux_eq_lem_9440 (e := e') (e' := e) ω] at c ⊢
      rw [aux_eq_lem_3837] at a c
      rw [← map_mul, aux_sym_4696 _ (ρ'.aux_decl_138 w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (aux_lem_31333 e c), map_zero]
    · rw [ρ] at b
      rw [aux_eq_lem_3837] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (aux_sym_9828 y (inj e a) (aux_lem_31333 e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.aux_decl_138 w, _, ρ.aux_sym_7356 q, (aux_eq_lem_3837 ω s).symm⟩
    · exact aux_sym_9439 y (by simpa only [aux_decl_16 e] using ρ'.aux_sym_7356 a)
  obtain ⟨c, b⟩ := norm_iff_lem_23.1 (aux_sym_10922.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := norm_iff_lem_23.1 (aux_sym_10922.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (aux_sym_5046 n ℚ_[p])ˣ →* (aux_sym_5046 n ℚ_[p])ˣ, ∀ g, (φ g).1 = aux_sym_4629 e' g.1 := ⟨Units.map (aux_sym_4629 e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, aux_sym_838⟩ : ∃ φ : (aux_sym_5046 n ℚ_[p])ˣ →* (aux_sym_5046 n ℚ_[p])ˣ, ∀ g, (φ g).1 = aux_sym_4629 e g.1 := ⟨Units.map (aux_sym_4629 e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = aux_sym_4629 e (φ g).1 := fun g => by rw [p1, aux_eq_lem_9440]
  have aux_sym_9404 : ∀ x ∈ aux_sym_3340 A' (aux_sym_4629 e ε), aux_sym_4629 e' x ∈ aux_sym_3340 A ε := fun x q => by have := ρ'.aux_decl_78 q; rwa [aux_eq_lem_9440] at this
  have aux_sym_10091 : ∀ {R g}, aux_sym_8252 R g → aux_sym_8252 (n * (n * (c' * R) * c)) (aux_sym_4629 e g) := fun q => aux_lem_32921 (aux_lem_32921 (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.aux_sym_216 ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.aux_sym_41 (g1 _ q).1, fun ω w => ?_⟩
      rw [← aux_eq_lem_9440 (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.aux_decl_138 w)).map (aux_sym_4629 e))
    (fun g q => g2 (φ g) (by rw [p1]; exact aux_sym_9404 _ q)) (norm_iff_lem_23.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (aux_sym_4629 e), ← map_sub, ← map_mul]
      exact aux_sym_10091 (aux_sym_8244 _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', aux_sym_9368, aux_sym_9616⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact aux_sym_10091 (r _ a)⟩
  refine ⟨aux_sym_4629 e' x, aux_sym_9404 x x1, aux_sym_4629 e' x', by rw [← map_mul, aux_sym_9368, map_one], fun g a => ?_⟩
  rw [← aux_eq_lem_9440 (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← aux_sym_838]
  exact aux_lem_32921 (aux_lem_32921 (b ()) (aux_sym_9616 (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, aux_sym_838, aux_eq_lem_9440])]))) (b' ())
theorem aux_lem_990 {a b : aux_sym_5046 n ℚ_[p]} (s : aux_sym_8252 1 a) (t : aux_sym_8252 1 b) : aux_sym_8252 1 (a * b) := aux_lem_5108 (S := PadicInt.subring p) s t
theorem aux_lem_17600 {a b : aux_sym_5046 n ℚ_[p]} (s : aux_sym_8252 1 a) (t : aux_sym_8252 1 b) : aux_sym_8252 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem aux_lem_27674 : aux_sym_8252 1 (1 : aux_sym_5046 n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem eventually_nhds_of_continuous_lem {F : aux_sym_5046 n ℚ_[p] → aux_sym_5046 n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, aux_sym_8252 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem aux_lem_9458 (aux_sym_9828 : aux_sym_2902.auxDef_11408) {D : AuxStruct54} (s : W.auxDef_194 D) : E.AuxStruct65 D := fun a z => by
  obtain ⟨⟨U, c1, c2, aux_sym_10146⟩, -⟩ := aux_sym_9828 D
  obtain ⟨t, y, -⟩ := aux_sym_10146 _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.aux_sym_5619 U by rw [c1.sup_eq_top]; trivial)
    rw [L.aux_sym_5935, add_mulVec, L.aux_eq_lem_10312 w, L.aux_iff_lem_1823.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.aux_lem_31391 (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem aux_sym_6107 {Λ : MatrixSumStruct n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem aux_sym_8678 (ex : aux_sym_10278.expISupDef) (fx : auxDef_2040) (aux_sym_1539 : E.auxDef_6171) (aux_sym_9828 : aux_sym_2902.auxDef_11408) : auxDef_756 := by
  intro D p _ M ε aux_sym_10448 aux_sym_7414 cp _ ⟨⟨idem, aux_sym_5619, aux_sym_6281⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : AuxStruct291 (L.aux_sym_5248 D.L ℚ_[p]) := ⟨L.aux_eq_lem_10312, L.aux_eq_lem_5927, fun y z => aux_sym_115 (L.det_ne_zero_lem_7 D.mem) fun x => (L.trace_eq_lem_82 x y).trans (z x)⟩
  have ce : ε ∈ aux_sym_2554 (L.aux_sym_5248 D.L ℚ_[p]) := aux_sym_3892.2 fun x => (aux_sym_5619 x).symm
  have c1 := sub_mem (one_mem _) ce
  have aux_sym_7858 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have aux_sym_3389 : aux_sym_8252 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (aux_lem_27674 i j) (be i j)
  have aux_sym_2756 : ∀ {a b : aux_sym_5046 D.n ℚ_[p]}, Commute (1 - ε) a → aux_sym_8252 1 ((1 - ε) * a) → aux_sym_8252 1 ((1 - ε) * b) → aux_sym_8252 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := aux_lem_990 s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, aux_sym_7858, mul_assoc] at this
  have aux_sym_3 : ∀ {x x' : aux_sym_5046 D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (aux_sym_5046 D.n ℚ_[p])ˣ :=
    { carrier := {g | (aux_sym_10576 (L.aux_sym_5248 D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ aux_sym_2554 (L.aux_sym_5248 D.L ℚ_[p]), Commute ω g.1) ∧ aux_sym_8252 1 ((1 - ε) * g.1) ∧ aux_sym_8252 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.aux_sym_255 (one_mem _), fun ω _ => .one_right ω⟩, aux_lem_990 aux_sym_3389 aux_lem_27674, aux_lem_990 aux_sym_3389 aux_lem_27674⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, aux_sym_2756 (a.1.2 _ c1) a.2.1 b.2.1,
        aux_sym_2756 (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.aux_decl_130 g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := aux_lem_2525 ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (aux_sym_6281.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.aux_eq_lem_2242 ce v).symm)⟩
      show ω *ᵥ L.aux_sym_5248 D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.aux_eq_lem_2242 w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, aux_sym_3892.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [aux_sym_7428, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.aux_sym_5248 D.L ℚ_[p] (Pi.single i 1) = E.AuxNs4262.aux_decl_38 _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.aux_eq_lem_15803, aux_sym_6107, aux_sym_6107]; ext; simp]
      exact congrArg _ ((map_mul (E.AuxNs4262.aux_decl_38 _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.AuxNs4262.aux_decl_38 _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.aux_sym_255 a.1, fun ω => aux_lem_19826 a.1⟩, a.2.symm ▸ aux_sym_3389, (aux_sym_3 a.2 g.mul_inv).symm ▸ aux_sym_3389⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', aux_sym_9368, aux_sym_9616⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => aux_lem_31827 (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.AuxNs4262.aux_decl_215 p D M).topologicalClosure := of_exp_lem_3 (P := (· ∈ (E.AuxNs4262.aux_decl_215 p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := aux_sym_1539 D p M z (aux_lem_9458 aux_sym_9828 aux_sym_10448) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse aux_sym_9368).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, aux_sym_1252, aux_sym_8663⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((eventually_nhds_of_continuous_lem continuousAt_id).and ((eventually_nhds_of_continuous_lem ci).and
    ((eventually_nhds_of_continuous_lem (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (eventually_nhds_of_continuous_lem (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.AuxNs4262.aux_iff_lem_1976 (Fact.out : p.Prime).pos).1 s
  have iq : (E.AuxNs4262.aux_decl_38 ℚ_[p] β)⁻¹ = aux_sym_274 β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.AuxNs4262.aux_decl_38 _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv aux_sym_9368, aux_sym_9368, id] at r1 r2 aux_sym_1252 aux_sym_8663
  have aux_sym_2519 : ∀ {a b : aux_sym_5046 D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → aux_sym_8252 1 (a - b) → aux_sym_8252 1 (ε + (1 - ε) * a) := fun q r => by
    convert aux_lem_17600 aux_lem_27674 (aux_lem_990 aux_sym_3389 r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, aux_sym_2519 x1.2 r1, aux_sym_2519 (aux_sym_3 x1.2 aux_sym_9368) r2⟩, fun g q => ?_⟩
  convert aux_lem_32921 (aux_lem_32921 (aux_lem_17600 aux_sym_1252 aux_lem_27674) (aux_sym_9616 g q)) (aux_lem_17600 aux_sym_8663 aux_lem_27674) using 1
  have aux_sym_647 : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 aux_sym_9368, one_mul]
  simp only [sub_add_cancel, mul_assoc, aux_sym_647]
  rfl

end aux_sym_6671.aux_sym_2639.aux_sym_6424
