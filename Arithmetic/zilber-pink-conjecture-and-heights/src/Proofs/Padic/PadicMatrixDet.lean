import Proofs.Matrix.MatrixDetLinearMapMem2
import Proofs.Padic.PadicMatrixZmodIff
import Proofs.Matrix.MatrixFinsetCard14
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (aux_sym_10576)
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892)
variable {D : AuxStruct54} {p d M N : ℕ} {α : aux_sym_5046 D.n ℚ} {a b k τ τ' : aux_sym_5046 D.n (aux_sym_1633 p)} {q q' : auxDef_9580 p} {r : ℝ}

def auxDef_8805 : Prop := primeDef_117 fun {D _ p _} _ _ => coprimeDef_7 D p

theorem aux_lem_16098 (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨aux_sym_10576.aux_decl_130 h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.matrix_subset_lem ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((aux_lem_12298 _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, aux_lem_7875])) m'⟩
theorem aux_lem_32975 (h : aux_sym_2031 q r a) (aux_sym_6612 : 0 ≤ r) (i) : aux_sym_2031 q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg aux_sym_6612 fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem aux_lem_21902 (h : aux_sym_2031 q r (a - 1)) (aux_sym_6612 : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : aux_sym_2031 q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (aux_lem_23791.mono (le_max_left _ _)).add ((aux_sym_2031.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) aux_sym_6612).aux_sym_191.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem aux_iff_lem_142 (h : 0 < N) : normDef_41 1 ((N : aux_sym_1633 p) • a) 0 ↔ ∀ q, aux_sym_2031 q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  aux_iff_lem_890.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (aux_sym_3122 q h), ← norm_mul]; rfl)
theorem aux_lem_27584 (hp : p.Prime) {A B : aux_sym_5046 D.n ℤ} (h : aux_sym_2711 M A B) : normDef_41 M (aux_sym_4055 p (aux_sym_3395 A)) (aux_sym_4055 p (aux_sym_3395 B)) := by
  choose Z aux_sym_5944 using h
  exact of_prime_lem_86 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
    simpa [aux_sym_3395] using this⟩
theorem aux_lem_2012 (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.aux_sym_3482]
theorem aux_sym_484 (e : Loc p) : e.w.auxDef_8896 e.v.σ := fun x m => (aux_lem_2012 e _).1 ((e.v.fr x).2 ((e.aux_sym_3482 x).1 m))

def ψ (q : auxDef_9580 p) : aux_sym_1633 p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def aux_sym_2157 (q : auxDef_9580 p) : Submonoid (aux_sym_5046 D.n (aux_sym_1633 p)) := (U D.L _).comap (ψ q).mapMatrix
theorem aux_iff_lem_91 : aux_sym_4055 p α ∈ aux_sym_2157 D q ↔ aux_decl_38 α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.AuxNs4533.aux_lem_11617 q.1.1
  have e : (ψ q).mapMatrix (aux_sym_4055 p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [aux_sym_2157, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (mem_of_ring_hom_lem_28 ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (mem_of_ring_hom_lem_28 ι.toRingHom h)⟩
theorem aux_mem_lem_1097 (h : b ∈ aux_sym_2157 D q) (h' : a * b ∈ aux_sym_2157 D q) : a ∈ aux_sym_2157 D q := aux_mem_lem_1276 h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem aux_sym_4076 (q : auxDef_9580 p) : ∃ χ : aux_sym_1633 p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ aux_sym_2157 D q :=
  let ⟨ι⟩ := E.AuxNs4533.aux_lem_11617 q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (mem_of_ring_hom_lem_28 ι.toRingHom h)⟩
theorem aux_sym_204 (aux_sym_3150 : auxDef_10840) (aux_sym_3546 : aux_sym_10863) {C : D.AuxNs171} (g : AuxStruct292 D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : auxDef_9580 p),
    (∀ a, AuxNs120 D.L a → a ^ N ∈ aux_sym_2157 D q) ∧ ∃ cl : aux_sym_5046 D.n (aux_sym_1633 p) → Fin N, ∀ a b, AuxNs120 D.L a → AuxNs120 D.L b → cl a = cl b → a * b⁻¹ ∈ aux_sym_2157 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.aux_sym_8571
  rw [← hP] at e
  obtain ⟨N, aux_sym_3759, h1, cl, h2⟩ := aux_sym_3546 _ _ _ σ
  refine ⟨N, aux_sym_3759, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := aux_sym_4076 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : aux_sym_5046 D.n (aux_sym_1633 p) →+* aux_sym_5046 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(aux_sym_4629 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, AuxNs120 D.L a → AuxNs120 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (aux_lem_29620 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ aux_sym_5566.G g.H₀ ⊤ ⊤ → a ∈ aux_sym_2157 D q := fun a h => let ⟨_, m, k⟩ := eq_of_matrix_lem_217 P.mul_inv e (aux_sym_1786 aux_sym_3150 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def aux_sym_1863 (q : auxDef_9580 p) (u : aux_sym_5046 D.n ℚ_[q.1.1]) (τ : aux_sym_5046 D.n (aux_sym_1633 p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem aux_sym_3901 (q : auxDef_9580 p) : (1 : aux_sym_5046 D.n (aux_sym_1633 p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem aux_sym_3137 (q : auxDef_9580 p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem aux_sym_1863.mul {u u'} (h : aux_sym_1863 q u τ) (h' : aux_sym_1863 q u' τ') : aux_sym_1863 q (u * u') (τ * τ') :=
  ⟨by rw [aux_sym_3137, h.1, h'.1], fun q' n => by rw [aux_sym_3137, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem aux_exists_lem_303 (u : aux_sym_5046 D.n ℚ_[q.1.1]) : ∃ τ, aux_sym_1863 q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : aux_sym_5046 D.n (aux_sym_1633 p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (aux_sym_3901 q')⟩
theorem aux_lem_32134 (h : τ.map (· q) = 1) (aux_sym_6612 : 0 ≤ r) : aux_sym_2031 q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (aux_sym_3901 q).symm) i j))).trans_le aux_sym_6612

variable [Fact p.Prime]
theorem aux_mem_lem_2534 (h : a ∈ aux_sym_2902 D p) (j : ℕ) : a ^ j ∈ aux_sym_2902 D p := by
  induction j with
  | zero => rw [pow_zero]; exact aux_mem_lem_1902 aux_lem_10156
  | succ j ih => rw [pow_succ]; exact aux_mem_lem_2510 ih h
theorem subring_complex_eq_lem_3 (aux_sym_3546 : aux_sym_10863) {C : D.AuxNs171} (e : aux_sym_6649 D C p) (h : aux_decl_38 α ∈ U D.L ℂ) {c : AuxNs6498.AuxStruct121 e.w C e.s M} {x y E} (on : c.aux_sym_7508 x y E) :
    ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E := by
  have g2 : U e.s.L ℂ ≤ aux_sym_5566.G e.H ⊤ ⊤ := e.hH.2.1 ▸ aux_sym_9453 aux_sym_3546 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) (e.hH.2.1 ▸ e.hH.1.aux_sym_9261) f1 f2
  exact (eq_of_matrix_lem_217 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem aux_exists_lem_232 {C : D.AuxNs171} (e : aux_sym_6649 D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.AuxNs1714 e.v.σ y y' u ∧
    aux_sym_9078.aux_sym_5591 (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.aux_sym_9828.fix _ (.inl (aux_sym_484 e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem aux_lem_20668 (h : a ∈ aux_sym_2902 D p) : AuxNs120 D.L a := by
  refine ⟨⟨⟨a, _, aux_eq_lem_4967 h3 h, aux_eq_lem_16587 h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine aux_sym_10576.mul (aux_lem_29620 (aux_sym_7115 p) h1.2.1.1) (aux_lem_1673 fun i => eq_of_prime_lem_114 aux_decl_168 h3 fun M l => aux_sym_2605.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := aux_sym_2605.1 e q
  have a1 := e.symm.aux_sym_828 (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_lem_29077 h2) (aux_lem_32975 aux_lem_23791 one_pos.le i)
  have a2 := aux_lem_32975 e (norm_nonneg _) i
  rw [one_mulVec, show aux_sym_4055 p (aux_sym_5088 γ) * _ = _ from aux_lem_29620 (aux_sym_7115 p) (aux_lem_11085 g).2.1.1 _] at a1
  rw [sub_mulVec, L.aux_sym_6328] at a2
  exact a1.trans (a2.aux_sym_828 e (norm_nonneg _) (aux_lem_32975 (aux_lem_24390 γ) one_pos.le i) (aux_lem_29077 h2))
theorem mem_of_coprime_lem (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ normDef_41 M (τ' * aux_sym_4055 p α) 1 ∧
    ∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α⁻¹ * τ)) : τ ∈ aux_sym_2902 D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : aux_sym_5046 D.n (aux_sym_1633 p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, aux_sym_4055 p α₀⁻¹ * τ, a1, by rw [← mul_assoc, aux_eq_lem_12394 a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h (3 * M) (by positivity)
  have t : ∀ q : auxDef_9580 p, aux_sym_2031 q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (aux_sym_4055 p (α₀⁻¹ * α) - aux_sym_4055 p α₀⁻¹ * τ) := fun q => by
    have := (aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 aux_sym_6691 q) (norm_nonneg _) (a3 q) aux_lem_23791
    rwa [e, mul_one, ← aux_eq_lem_7517] at this
  have k := aux_lem_5129 (aux_lem_33225 a1) aux_sym_8407
  obtain ⟨γ, g, e'⟩ := aux_lem_24660 k (c₀.mul_left c₁) three_pos (aux_sym_10146 h3) ⟨aux_mem_lem_2260 k, aux_sym_2605.2 fun q => ((t q).mono
    (aux_sym_7175 q (dvd_mul_right _ _))).trans (aux_lem_10189 (aux_sym_2605.1 a2 q) (norm_nonneg _) ((e _ _).trans (aux_eq_lem_12667 a1)) (mul_one 1) (a3 q) aux_lem_23791),
    aux_iff_lem_890.2 fun q => by
      rw [aux_eq_lem_7517, Matrix.mul_inv_rev, aux_eq_lem_13502 aux_sym_8407, inv_eq_left_inv (aux_eq_lem_12394 a1), ← e]
      exact (aux_sym_5404 q).aux_lem_3202 ((aux_sym_2605.1 a2 q).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791)⟩
  exact ⟨γ, g, aux_sym_2605.2 fun q => e' ▸ (t q).mono (aux_sym_7175 q (dvd_mul_left _ _))⟩
theorem aux_mem_lem_954 (aux_sym_1539 : E.auxDef_6171) (aux_sym_6833 : E.AuxStruct65 D) {u : aux_sym_5046 D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ aux_sym_2902 D p, aux_sym_1863 q u τ := by
  refine of_exp_lem_21 (P := fun u => ∃ τ ∈ aux_sym_2902 D p, aux_sym_1863 q u τ) ⟨1, aux_mem_lem_1902 aux_lem_10156, aux_sym_3901 q, fun q' _ => aux_sym_3901 q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, aux_mem_lem_2510 a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := aux_exists_lem_303 (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := aux_exists_lem_303 (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := eq_of_prime_lem_114 aux_decl_168 h3 fun M _ => aux_sym_2605.2 fun q' => aux_lem_32134 (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, aux_sym_9577, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, mem_of_coprime_lem h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := aux_decl_365 q.1.2 m
  have o := aux_sym_3122 q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', aux_sym_6438, aux_sym_6135⟩, aux_sym_1912⟩, a7⟩ := aux_sym_1539 D q.1.1 M' Z aux_sym_6833 m' c' z _ (div_pos o aux_sym_9577)
  have k := aux_iff_lem_2089.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, aux_lem_16098 a1 a3, ⟨A, aux_sym_6438⟩, A', aux_sym_6135⟩
  have s : aux_sym_2031 q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * aux_sym_4055 p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ aux_sym_9577.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact aux_sym_2031.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) aux_sym_9577.le (div_pos o aux_sym_9577).le
  refine ⟨_, α, aux_sym_1175 aux_decl_168 q j, k, aux_sym_2605.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (aux_sym_7175 q (dvd_mul_right _ _))
  · have := (aux_lem_32134 (t'.2 q' c) (norm_nonneg _)).aux_sym_828 (b := aux_sym_4055 p α) (b' := aux_sym_4055 p 1) (fun i j => (of_prime_lem_86 q.1.2 aux_sym_1912 i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((aux_lem_32134 (t'.2 q' c) le_rfl).aux_lem_16179 one_pos.le aux_lem_23791)
      (by rw [aux_eq_lem_7028]; exact aux_lem_23791)
    rwa [aux_eq_lem_7028, mul_one] at this
  · exact c ▸ aux_lem_21902 s o.le ((aux_sym_7175 q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, aux_eq_lem_12667 k])
  · exact ((norm_lem_6 (aux_lem_33225 k)).mono (by
      rw [Nat.cast_pow, norm_pow, aux_sym_10535 q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).aux_lem_3202
      ((aux_lem_32134 (t.2 q' c) le_rfl).aux_lem_16179 one_pos.le aux_lem_23791)
theorem aux_mem_lem_667 {C : D.AuxNs171} (e : aux_sym_6649 D C p) {y y' u} (h : C.AuxNs1714 e.v.σ y y' u) : ∃ u' ∈ aux_sym_8795 D p 3, AuxNs6770 u u' := by
  obtain ⟨u', l⟩ := aux_decl_25 aux_decl_168 (fun M => aux_sym_4055 p (aux_sym_3395 (u M))) fun M M' m _ d => aux_lem_27584 aux_decl_168 ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.aux_sym_9828.aux_sym_7902
  have k := aux_mem_lem_856 d1 d2
  have : u' * (aux_sym_4055 p e.δ)⁻¹ ∈ aux_sym_995 D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.aux_sym_7269.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.aux_sym_9828.aux_sym_6874.1 _ _ _ (aux_sym_484 e.toLoc) a1 M 0 c
    refine ⟨γ, g, aux_sym_2605.2 fun q => ?_⟩
    have := ((((aux_sym_2605.1 (of_prime_lem_86 aux_decl_168 b) q).trans (aux_sym_2605.1 (aux_lem_27584 aux_decl_168 a2) q)).trans (aux_sym_2605.1 (l _ (by positivity)
      ((aux_sym_10146 h3).mul_left c)) q)).mono (aux_sym_7175 q (dvd_mul_left M 3))).mul (aux_iff_lem_890.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, aux_eq_lem_7517, mul_assoc, aux_eq_lem_4967 h3 k.1, mul_one] at this
  have m := aux_lem_15787 (aux_mem_lem_1566 h3 this) k
  rw [mul_assoc, aux_eq_lem_16587 h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem aux_sym_9205 : auxDef_8778 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, aux_mem_lem_1566 h3 (aux_mem_lem_2415 g), fun M m _ => aux_lem_27584 aux_decl_168 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := aux_exists_lem_232 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_mem_lem_667 h3 e m
    refine ⟨a * b, aux_lem_15787 a1 aux_sym_8407, fun M m c => aux_sym_2605.2 fun q => aux_sym_2031.trans ?_ ((aux_sym_2605.1 (a2 M m c) q).aux_sym_828
      (aux_sym_2605.1 (aux_sym_6691 M m c) q) (norm_nonneg _) (aux_lem_23385 _) (aux_lem_12701 aux_sym_8407))⟩
    have := (aux_sym_2605.1 (aux_lem_27584 aux_decl_168 (L.aux_lem_7282 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, aux_eq_lem_7136, aux_eq_lem_7517] at this⟩

variable (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840)
include aux_sym_9735 aux_sym_3150
theorem mem_of_norm_lem_5 (h : a ∈ aux_sym_2902 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : aux_sym_2031 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ aux_sym_2157 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine aux_sym_3679 aux_sym_9735 aux_sym_3150 (L.det_ne_zero_lem_7 D.mem) (aux_lem_16091 (ψ q) (aux_lem_20668 h3 h)) (pow_nonneg (aux_sym_3122 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (aux_sym_3122 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (aux_sym_10535 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem aux_mem_lem_2759 (h : k ∈ aux_sym_8795 D p 3) : k ∈ aux_sym_2157 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  mem_of_norm_lem_5 h3 aux_sym_9735 aux_sym_3150 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact aux_sym_2605.1 h.2.1 _)
theorem aux_mem_lem_2217 (h : k ∈ aux_sym_995 D p) : k ∈ aux_sym_2157 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (aux_sym_1175 aux_decl_168 q 2)
  have := mul_mem (aux_iff_lem_91.2 (aux_iff_lem_91.1 (aux_mem_lem_2759 h3 aux_sym_9735 aux_sym_3150 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g))))) (mem_of_norm_lem_5 h3 aux_sym_9735 aux_sym_3150 (q := q) (j := 2)
    (aux_mem_lem_2510 (aux_mem_lem_2260 (aux_lem_33225 (aux_lem_11085 g))) (aux_mem_lem_1902 h)) (by have := q.1.2.two_le; omega) (by
      rw [← aux_eq_lem_12667 (aux_lem_11085 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, aux_lem_692, ← one_mul ‖_‖]
      exact (aux_lem_24390 _).mul (aux_sym_2605.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, aux_eq_lem_12394 (aux_lem_11085 g), one_mul] at this
theorem aux_mem_lem_2592 (h : k ∈ aux_sym_8795 D p 3) : k ∈ aux_sym_2157 D q := by
  have := aux_mem_lem_2759 h3 aux_sym_9735 aux_sym_3150 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (aux_iff_lem_91.2 (aux_iff_lem_91.1 (aux_mem_lem_1097 (aux_mem_lem_2217 h3 aux_sym_9735 aux_sym_3150 h2) this))) (aux_mem_lem_2217 h3 aux_sym_9735 aux_sym_3150 h2)
theorem aux_iff_lem_968 (aux_sym_3546 : aux_sym_10863) (aux_sym_6833 : E.AuxStruct65 D) {C : D.AuxNs171} (e : aux_sym_6649 D C p) (q : auxDef_9580 p) : a ∈ e.aux_sym_6952 ↔ a ∈ aux_sym_2902 D p ∧ a ∈ aux_sym_2157 D q := by
  have hk : (aux_sym_9261 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.aux_sym_9261
  have g1 : aux_sym_5566.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ aux_sym_1786 aux_sym_3150 e.hH.1
  constructor
  · rintro ⟨d, α, k, aux_sym_5336, a1, rfl, h⟩
    refine ⟨aux_mem_lem_2510 (aux_mem_lem_2260 a1) aux_sym_5336.1, mul_mem (aux_iff_lem_91.2 ?_) (aux_mem_lem_2592 h3 aux_sym_9735 aux_sym_3150 aux_sym_5336)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
    obtain ⟨c, m, x, E, on⟩ := e.fld_1150.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, aux_sym_2616, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, aux_sym_7098⟩ := aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) hk f1 f2
    have aux_sym_9858 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [aux_sym_7098, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := eq_of_matrix_lem_800 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (aux_sym_7098 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← eq_of_matrix_lem_935 (aux_sym_9858 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, aux_sym_9858 x⟩) (g1 m')
    have c1 : S * E ∈ aux_decl_138 D.L ℂ := aux_sym_3892.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact aux_mem_lem_706 aux_sym_6833 (h_step_565 := 1 - S * E) (fun x => (aux_sym_2616 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, aux_eq_lem_3102 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, aux_sym_5336⟩, h⟩
    exact ⟨d, α, k, aux_mem_lem_1566 h3 aux_sym_5336, a1, rfl, fun _ _ _ _ _ => subring_complex_eq_lem_3 aux_sym_3546 e (aux_iff_lem_91.1 (aux_mem_lem_1097 (aux_mem_lem_2217 h3 aux_sym_9735 aux_sym_3150 aux_sym_5336) h))⟩
omit h3

theorem aux_sym_3660 (aux_sym_3546 : aux_sym_10863) : primeDef_117 fun {D _ p _} e _ => ∀ d α, aux_sym_10430 D D d α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.aux_sym_7508 x y E →
    ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => subring_complex_eq_lem_3 aux_sym_3546 e (aux_iff_lem_91.1 (aux_mem_lem_2759 h3 aux_sym_9735 aux_sym_3150 m))⟩

theorem aux_sym_9570 (aux_sym_3546 : aux_sym_10863) (aux_sym_8571 : auxDef_13442) : auxDef_4023 := fun D _ g s => by
  obtain ⟨N, aux_sym_3759, h⟩ := aux_sym_204 aux_sym_3150 aux_sym_3546 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => aux_iff_lem_968 (a := a) h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 (aux_sym_8571 D _ s g.aux_sym_7269).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨aux_lem_20668 h3 m, (k (aux_lem_9409 p).some _).2 ⟨aux_mem_lem_2534 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (aux_lem_20668 h3 m)) 3⟩⟩⟩

theorem aux_sym_175 (aux_sym_3546 : aux_sym_10863) (aux_sym_8571 : auxDef_13442) (aux_sym_1539 : E.auxDef_6171) (aux_sym_9389 : auxDef_8805) : auxDef_14198 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := aux_sym_3150 _ D.L (L.det_ne_zero_lem_7 D.mem)
  obtain ⟨c', -, aux_sym_9389⟩ := aux_sym_9389 D C g s
  have aux_sym_6833 := (aux_sym_8571 D _ s g.aux_sym_7269).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => aux_iff_lem_968 (a := a) h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_6833 e q
  obtain ⟨q⟩ := aux_lem_9409 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => aux_mem_lem_667 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨aux_mem_lem_1902 aux_lem_10156, fun a m => ⟨(aux_lem_20668 h3 m).1, (aux_eq_lem_11680 h3 m).2, fun _ => aux_mem_lem_2510 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨aux_mem_lem_1902 aux_lem_10156, one_mem _⟩, fun a m => ⟨(aux_lem_20668 h3 m.1).1, ⟨(aux_eq_lem_11680 h3 m.1).2, aux_mem_lem_1097 m.2 (by
        rw [aux_eq_lem_16587 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨aux_mem_lem_2510 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨aux_mem_lem_2615, fun a m => ⟨(aux_lem_20668 h3 m.1).1, aux_lem_17792 h3 m, fun _ => aux_lem_15787 m⟩⟩
  · have u := (aux_lem_20668 h3 m).1
    obtain ⟨d, α, k, a1, rfl, aux_sym_5336⟩ := m
    refine ⟨d, a1.1, u, (aux_iff_lem_142 a1.1).2 fun q => ?_, (aux_iff_lem_142 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (norm_lem_6 a1).mul (aux_lem_29077 aux_sym_5336) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, aux_eq_lem_13502 a1]
      simpa only [one_mul] using (aux_iff_lem_890.1 (aux_mem_lem_1566 h3 aux_sym_5336).2.2 q).mul (norm_lem_6 (aux_lem_33225 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := aux_sym_1319 h3 (aux_sym_9389 p e eg (by omega)) m
    exact ⟨d, _, a1, aux_lem_33225 a2, by rwa [inv_eq_left_inv (aux_eq_lem_12394 a2)]⟩
  · obtain ⟨u, u1, aux_sym_8753⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := aux_mem_lem_954 h3 aux_sym_1539 aux_sym_6833 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, mem_of_ring_hom_lem_28 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [aux_sym_8753 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end aux_sym_6671.aux_sym_4504.B
