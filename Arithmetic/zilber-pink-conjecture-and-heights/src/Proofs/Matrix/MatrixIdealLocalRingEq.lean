import Proofs.Matrix.MatrixLocalRingPrime
import Proofs.MvPolynomial.MvpolyMatrixIdeal34

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3591
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.X AuxNs4163 IsLocalRing
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open aux_sym_5566 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : aux_sym_8950 p W m} {H : aux_sym_7836.AuxNs4060 n l}
theorem aux_lem_12 (w : aux_sym_4396 p W) (aux_sym_4847 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (el : aux_sym_8539) {π} (a : aux_sym_10576 U V π) (aux_sym_4494 : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.aux_sym_4509)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.aux_sym_4509, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((aux_sym_6695 p W).comap y) (⨅ z ∈ 𝒪, (aux_sym_6695 p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, aux_sym_4537, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (aux_sym_4847 p W m V w).2.2.1 𝔪 aux_sym_4537
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((aux_sym_7858 p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ aux_sym_6695 p W := le (e.ge (show y (f - U.j (y f)) ∈ aux_sym_6695 p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.aux_sym_4775 z).trans sz) _] at this))
  exact ⟨z', (a.aux_sym_4775 z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem aux_sym_5619 (δ : aux_sym_5566.aux_sym_10.AuxNs1249 H A) {π g : aux_sym_5046 n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine aux_sym_5566.aux_sym_10.aux_lem_28196 (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [aux_sym_5566.aux_sym_10.aux_sym_2003, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.aux_decl_300 (aux_sym_5566.aux_eq_lem_6703 (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [aux_sym_5566.aux_sym_92, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' M : ℕ} {a : aux_sym_9729 e L} {c : aux_sym_9729 e L'} {θ : aux_sym_5046 D.n ℚ}
  {y : aux_sym_3583 D.n ℝ} {E : AuxStruct153 e}
theorem aux_lem_13321 {S} (h : AuxNs6498.AuxNs5559 D e.r 3 S θ) : AuxStruct26 D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((aux_decl_168 (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.aux_sym_7617.2.2.1)).symm).pow_left j, h⟩
theorem ring_hom_sum_eq_lem (eps : ringHomSumDef) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.aux_sym_7508 x y E → a.aux_sym_7508 x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.fld_1150.fn L a ha
  obtain ⟨h, m, aux_sym_4369⟩ := e.fld_1150.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ aux_sym_4369
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' aux_sym_6589 using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ aux_sym_6695 p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (ideal_comap_le_of_ring_hom_lem x (map_natCast x p ▸ aux_mem_lem_1844 e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← aux_sym_6589]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => aux_sym_1626 o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def aux_sym_2117 (ξ : a.R →+* e.w.V) (θ : aux_sym_5046 D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ auxDef_3608 e.H ⊤ Γ ∧ ∀ x y E, a.aux_sym_7508 x y E → aux_sym_79 θ y = y → IsUnit (x ω) →
  E * aux_decl_38 θ = (Γ.map x).map e.w.V.subtype * E
theorem eq_of_ring_hom_lem_365 (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : aux_sym_5046 e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * aux_decl_38 θ =
    (Γ.map x).map e.w.V.subtype * E) : E * aux_decl_38 θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, eq_of_ring_hom_lem_79, aux_eq_lem_13814,
    Matrix.one_mul]
namespace aux_sym_3214
variable (κ : aux_sym_3214 e)
include κ
theorem deep (eps : ringHomSumDef) (i : AuxNs6498.auxDef_8790 e.w 𝒞 y) {s : Set (aux_sym_5046 D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, AuxStruct26 D p θ ∧ aux_sym_79 θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.aux_sym_7508 ξ y E ∧ ∀ θ ∈ s, aux_sym_2117 a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.fld_1150.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, aux_sym_3979, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, aux_sym_1860⟩ := κ.aux_decl_369 aux_sym_3979 ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ aux_lem_28887 (aux_lem_6248 o₁)
    refine ⟨M', c', c, hc, ζ, E', aux_sym_1860, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := ring_hom_sum_eq_lem eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, aux_lem_31527 gi (aux_lem_6248 o₂), fun x y E o f z => eq_of_ring_hom_lem_365 g ?_⟩
      obtain ⟨E₂, w, w'⟩ := aux_eq_lem_2389 κ.aux_lem_226 aux_sym_2187 o₂ o
      have r := aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', aux_eq_lem_15347 κ.aux_lem_226 aux_sym_2187 w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, aux_lem_31527 gi (aux_lem_31527 (of_ring_hom_lem_48 b η) (aux_lem_6248 o₁)), fun x y E o f z => eq_of_ring_hom_lem_365 g (by
      rw [t _ _ _ (aux_lem_15920 κ.aux_lem_226 aux_sym_2187 o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem aux_sym_115 {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => aux_mem_lem_1844 e.toLoc (isUnit_of_dvd_unit (of_ring_hom_lem_150 e.ι d) h)
end aux_sym_3214

end aux_sym_6671.aux_sym_6390.AuxNs3591
