import Proofs.Derivation.DerivationMvpolyMatrixIff5
import Proofs.MvPolynomial.MvpolyMatrixDetDefs12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs6655
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_6650
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : aux_sym_8950 p W m}
  {β : A →+* B}

theorem aux_sym_1704 (s : aux_sym_305 p β) (q : (aux_sym_6695 p B).IsPrime) : (aux_sym_6695 p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (aux_sym_6671.aux_sym_6522.aux_le_lem β) : (aux_sym_6695 p B).comap β = aux_sym_6695 p A) ▸ q.comap β
theorem aux_sym_6000 (el : aux_sym_8539) (hp : p.Prime) {η : R →+* S} (k : AuxNs4262 p S) (aux_sym_4369 : AuxNs2954 p η) (s : aux_sym_305 p β) (a : IsAdicComplete (aux_sym_6695 p A) A)
    (b : IsAdicComplete (aux_sym_6695 p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (aux_sym_6695 p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := aux_sym_111 s ((mk _).comp F) h
  have i : Function.Injective (aux_sym_7848 (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k aux_sym_4369 _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k aux_sym_4369 _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem aux_lem_1673 {τ π l} (a : aux_sym_10576 U T τ) (b : aux_sym_10576 U V π) (e : RingHom.comp l τ = π) : aux_sym_10576 T V l :=
  ⟨(a.aux_sym_4775 l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem aux_sym_1023 {π : U.S →+* V.S} {z s u} (k : u ∈ s) : aux_sym_4191 π z s → aux_sym_4191 π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem aux_decl_401 {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (of_ring_hom_lem_150 x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem aux_sym_5928 (w : aux_sym_4396 p W) (el : aux_sym_8539) (ex : aux_sym_9697) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (aux_sym_5086 : aux_sym_7947) {π} (a : aux_sym_10576 U V π) (d : U.aux_sym_9049) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ aux_sym_6695 p R)} (aux_sym_4369 : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : aux_sym_305 p β) (aux_sym_741 : IsAdicComplete (aux_sym_6695 p A) A)
    (aux_sym_3044 : IsAdicComplete (aux_sym_6695 p B) B) [Nontrivial B] (q : (aux_sym_6695 p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : aux_sym_8950 p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), aux_sym_10576 U U' τ ∧ aux_sym_10576 V V' ρ ∧
      aux_sym_10576 U' V' ω ∧ U'.aux_sym_9049 ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have aux_sym_8463 : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := aux_decl_367 w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (aux_sym_6671.aux_sym_6522.aux_le_lem f n) aux_sym_8463))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f aux_sym_741 aux_sym_8463
  obtain ⟨V₁, ρ₁, ω₁, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9368⟩ := aux_sym_10405 w aux_sym_10091 aux_sym_7858 a a1
  obtain ⟨F₁, rfl, c1⟩ := aux_sym_9368 B F (β.comp f₁) aux_sym_3044 e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun aux_sym_5404
  obtain ⟨T, τ, l, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_7063 w ex el aux_sym_6691 (((aux_sym_5086 p W m U₁ w).2 V₁ ω₁ aux_sym_6691).2.2.1 d1 F₁.domain_nontrivial).1 C aux_sym_4369
    (aux_sym_7848 (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (aux_sym_7848 (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (of_ring_hom_lem_150 ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (aux_lem_29374.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, aux_sym_9157⟩ := aux_sym_6000 el w.1 T.pad ((aux_sym_7858 p W m U₁ w).1 T τ g1) s aux_sym_741 aux_sym_3044 (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (aux_sym_10718 (((mk _).comp β).range.comap (aux_sym_7848 F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (aux_lem_29374.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, aux_sym_7635, aux_sym_4725, rfl⟩ := aux_sym_158 w e1 aux_sym_741 q f₂
  obtain ⟨V₂, ρ₂, ω, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_9616⟩ := aux_sym_10405 w aux_sym_10091 aux_sym_7858 (aux_lem_1673 g1 aux_sym_6691 g2) aux_sym_7635
  obtain ⟨F₂, -⟩ := aux_sym_9616 B F₁ (β.comp f₃) aux_sym_3044 aux_sym_9157
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun aux_sym_725
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp aux_sym_7635, aux_sym_8407.comp aux_sym_7167, aux_sym_4350, aux_sym_4725, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (aux_sym_8244 (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ of_ring_hom_lem_150 ρ₂ (aux_lem_29374.1 n)⟩⟩
theorem of_ring_hom_lem_103 [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := aux_lem_2414 (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem of_det_subring_lem [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : aux_sym_5046 n B} {k : aux_sym_5046 n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem aux_sym_8275 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ} {g : aux_sym_5046 n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ aux_sym_5566.aux_sym_1389 ⊤ μ) : AuxNs6441 H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def aux_sym_4588 : Prop := auxDef_4276 fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], AuxNs4262 p A → aux_sym_4504.aux_sym_6424.AuxStruct77 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ AuxNs420 p H μ σ N,
  AuxNs6441 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem aux_decl_292 : aux_sym_4588 := fun _ _ H s => (aux_decl_173 s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : aux_sym_5566.AuxStruct77 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.aux_sym_843),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.aux_sym_843), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.aux_sym_8728 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_5566.aux_sym_7816 i] at this
      rw [aux_sym_5566.aux_sym_7816]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨aux_sym_3805 (aux_lem_29681 _) (aux_sym_8275 fun i j => not_imp_comm.1 ((γ.aux_le_lem_5300 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, eq_of_ring_hom_lem_414, aux_sym_2809, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (aux_sym_1904 ((γ.aux_lem_22736 h).1.map j.mapMatrix)).isRegular⟩

end aux_sym_6671.aux_sym_6390.AuxNs6655
