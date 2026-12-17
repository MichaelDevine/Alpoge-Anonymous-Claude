import Proofs.MvPolynomial.MvpolyPolyMatrix172
import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.Matrix.MatrixDetIdealEq5
import Proofs.Derivation.DerivationMvpolyMatrixEq60
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 TensorProduct
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : aux_sym_8950 p W m}

theorem aux_lem_29374 {a b : A} : mk (aux_sym_6695 p A) a = mk (aux_sym_6695 p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev aux_sym_7848 (f : A →+* B) : A ⧸ aux_sym_6695 p A →+* B ⧸ aux_sym_6695 p B := Ideal.quotientMap _ f (aux_sym_6671.aux_sym_6522.aux_le_lem f)
theorem aux_lem_2414 (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem aux_sym_111 {β : A →+* B} (s : aux_sym_305 p β) (F : S →+* B ⧸ aux_sym_6695 p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ aux_sym_6695 p A, (aux_sym_7848 β).comp g = F :=
  aux_lem_2414 _ (Ideal.quotientMap_injective' (f := β) (I := aux_sym_6695 p B) (J := aux_sym_6695 p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem of_ring_hom_lem_80 {i : A →+* B} {f : A ⧸ aux_sym_6695 p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = aux_sym_6695 p B) (e : q.comp i = f.comp (mk _)) : AuxNs2954 p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem injective_of_ring_hom_lem_8 [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem eq_of_ideal_ring_hom_lem_13 [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem aux_sym_6291 {ι : Type*} [Finite ι] (d : U.aux_sym_9049) {𝒪} (h : U.aux_sym_10647 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.aux_sym_10647 (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, aux_sym_8950.aux_sym_10647, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem aux_mem_lem_2670 (d : U.aux_sym_9049) {𝒪} (h : U.aux_sym_10647 𝒪) : ∃ z ∈ U.aux_sym_4509, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem aux_lem_8224 {π 𝒪} (a : aux_sym_10576 U V π) (s : aux_sym_305 p π) (h : V.aux_sym_10647 {z | z.comp π ∈ 𝒪}) : U.aux_sym_10647 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.aux_sym_4775 z).trans b) c)
variable (w : aux_sym_4396 p W)
include w
theorem aux_mem_lem_102 (d : U.aux_sym_9049) {𝒪} (h : U.aux_sym_10647 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.aux_sym_10647 {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, aux_lem_4324 w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem aux_decl_367 (aux_sym_4847 : auxDef_12116) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (aux_sym_5409 : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : aux_sym_8950 p W m) (π : _), aux_sym_10576 U V π ∧ V.aux_sym_9049 ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (aux_sym_6695 p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (aux_sym_4847 p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c aux_sym_5409)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ aux_sym_6695 p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ of_ring_hom_lem_150 π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem ring_hom_eq_lem_53 (aux_sym_4847 : auxDef_12116) (U : aux_sym_8950 p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → aux_sym_8950 p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), AuxNs4262 p A → (aux_sym_6695 p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, aux_sym_10576 U (V i) (π i) ∧ (V i).aux_sym_9049 ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (aux_sym_6695 p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (aux_sym_4847 p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => aux_decl_367 w aux_sym_4847 (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, aux_lem_4324 q r t⟩
theorem aux_lem_6850 (aux_sym_4847 : auxDef_13114) (d : U.aux_sym_9049) {z θ} (s : z ∈ U.aux_sym_4509) (h : U.aux_sym_2678 z θ) : aux_sym_305 p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (aux_sym_4847 p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (aux_sym_6671.aux_sym_6522.aux_le_lem z u) a))
theorem aux_lem_17590 (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : mvpolyDetRingHomDef) {ι : Type} (V : ι → aux_sym_8950 p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, aux_sym_10576 U (V i) (π i)) (s : Finset ι) :
    ∃ (T : aux_sym_8950 p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), aux_sym_10576 U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (aux_sym_6695 p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), aux_sym_10576.aux_decl_6, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := aux_sym_10405 w aux_sym_10091 aux_sym_4847 a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans aux_sym_7014.symm)
    exact ⟨y, aux_sym_7014, fun i a => r2 i a A v y aux_sym_619 y2⟩
theorem aux_eq_lem_11666 (aux_sym_4847 : mvpolyDetRingHomDef) (θ : U.S →+* A) (h : IsHausdorff (aux_sym_6695 p A) A) (δ : Fin m → aux_sym_10287 A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : aux_sym_10287 U.S) : ∃ d' : aux_sym_10287 A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := aux_sym_4847 p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem aux_sym_6987 (aux_sym_4847 : mvpolyDetRingHomDef) (θ : U.S →+* A) (h : IsHausdorff (aux_sym_6695 p A) A) (d : aux_sym_10287 A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := aux_sym_4847 p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem of_mvpoly_ring_hom_lem_10 (d : U.aux_sym_9049) [IsDomain (R ⧸ aux_sym_6695 p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ aux_sym_6695 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : aux_sym_305 p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.aux_sym_4369
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (aux_sym_6695 p W))) = aux_sym_6695 p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (aux_sym_6695 p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (aux_sym_7848 (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((eq_of_ideal_ring_hom_lem_13 f1 (Q := RingHom.ker (aux_sym_7848 x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : aux_sym_7848 x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((aux_sym_7848 x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (injective_of_ring_hom_lem_8 g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (aux_sym_6695 p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ aux_sym_6695 p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem aux_sym_7063 (ex : aux_sym_9697) (el : aux_sym_8539) {π} (a : aux_sym_10576 U V π) (s : aux_sym_305 p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ aux_sym_6695 p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : aux_sym_8950 p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), aux_sym_10576 U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ aux_sym_6695 p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := aux_sym_111 s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have aux_sym_4369 : (algebraMap (U.S ⧸ aux_sym_6695 p U.S) ((U.S ⧸ aux_sym_6695 p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := ex p U.S _ _ U.pad.1 aux_sym_4369
  let M := Algebra.TensorProduct.productMap (R := C) ⟨aux_sym_7848 π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = aux_sym_7848 π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, aux_sym_1247⟩, -⟩ := el p U.S B V.S i w.1 aux_sym_8407 (of_ring_hom_lem_80 aux_sym_4369 aux_sym_6691 aux_sym_5404 aux_sym_9087) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, aux_sym_9087]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have aux_sym_2187 : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i aux_sym_8407 (of_ring_hom_lem_80 aux_sym_4369 aux_sym_6691 aux_sym_5404 aux_sym_9087), i, l, ⟨rfl, fun _ => rfl⟩, aux_sym_1247, fun r => (aux_sym_6691 (1 ⊗ₜ r)).imp fun v e =>
    ((aux_sym_2187 v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z aux_sym_7014 aux_sym_619 v => (congrArg (· ∈ Z) (aux_sym_2187 v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (aux_sym_7014 u) (aux_sym_619 r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem aux_sym_3403 {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ aux_sym_6695 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    AuxNs2954 p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show aux_sym_6695 p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : aux_sym_5046 n A}
theorem aux_lem_6258 {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} (i : Function.Injective θ) {d : aux_sym_10287 A} {d' : aux_sym_10287 B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : derivationRingHomSumDef H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : derivationRingHomSumDef H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → aux_sym_3583 n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [derivationRingHomSumDef, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← aux_eq_lem_10227, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem aux_lem_11536 (G : aux_sym_4504.aux_sym_6424.AuxStruct77 H μ A) (i : Function.Injective θ) (h : AuxNs120 H.L (g.map θ)) : AuxNs120 H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * aux_sym_9261 H.L A).det) (by
    rw [← det_mul, show gᵀ * aux_sym_9261 H.L A * g = aux_sym_9261 H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, aux_eq_lem_6327, transpose_map]; exact L.aux_sym_10576.aux_sym_9261 h.2 (mul_nonsing_inv _ (aux_sym_1904 h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058]; exact h.2 _)⟩

end aux_sym_6671.aux_sym_6390.aux_sym_6650
