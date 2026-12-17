import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1128
open aux_sym_6463.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry AuxNs2369 Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : aux_sym_2482 K L m} {R : Subring K} {Q : Fin m → aux_sym_360 K L}
  {E M : Type} [Field E] [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : aux_sym_2892 Δ R Q E P)

abbrev ring (b : Bool) : Subring M := aux_sym_2147 (⊤ : Subring E) (if b then φ.x⁻¹ else φ.x)

def aux_sym_81 (b : Bool) : Δ.ring R b →+* ring φ b := (φ.χ b).codRestrict _ fun y => (φ.range b).le (aux_sym_6336 ⟨y, rfl⟩)

def aux_sym_281 (b : Bool) : E →+* ring φ b := (algebraMap E M).codRestrict _ fun _ => (φ.range b).le (alg_hom_mem_of_subring_lem trivial)

theorem alg_hom_eq_lem_322 (b : Bool) : (ring φ b).subtype.comp (aux_sym_281 φ b) = algebraMap E M := RingHom.ext fun _ => rfl

theorem alg_hom_lem (b : Bool) : IsPushout (CommRingCat.ofHom φ.ψ) (CommRingCat.ofHom (algebraMap R (Δ.ring R b)))
    (CommRingCat.ofHom (aux_sym_281 φ b)) (CommRingCat.ofHom (aux_sym_81 φ b)) := by
  let := φ.ψ.toAlgebra
  have H := CommRingCat.isPushout_tensorProduct R E (Δ.ring R b)
  have w : CommRingCat.ofHom (algebraMap R E) ≫ CommRingCat.ofHom (aux_sym_281 φ b) =
      CommRingCat.ofHom (algebraMap R (Δ.ring R b)) ≫ CommRingCat.ofHom (aux_sym_81 φ b) :=
    CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext (φ.const b a).symm)
  let Λ := H.desc _ _ w
  have h1 : ∀ a, Λ (a ⊗ₜ 1) = aux_sym_281 φ b a := fun a => ConcreteCategory.congr_hom (H.inl_desc _ _ w) a
  have h2 : ∀ y, Λ (1 ⊗ₜ y) = aux_sym_81 φ b y := fun y => ConcreteCategory.congr_hom (H.inr_desc _ _ w) y
  have : IsIso Λ := by
    refine (ConcreteCategory.isIso_iff_bijective Λ).2 ⟨?_, fun z => ?_⟩
    · refine Function.Injective.of_comp (f := Subtype.val) (φ.inj b ((ring φ b).subtype.comp Λ.hom) fun a y => ?_)
      have : a ⊗ₜ[R] y = (a ⊗ₜ 1) * (1 ⊗ₜ y) := by simp
      rw [this, map_mul]
      exact congrArg₂ (· * ·) (congrArg Subtype.val (h1 a)) (congrArg Subtype.val (h2 y))
    · have : ring φ b ≤ ((ring φ b).subtype.comp Λ.hom).range := (φ.range b).ge.trans (aux_lem_7105.2
        ⟨fun a _ => ⟨_, congrArg Subtype.val (h1 a)⟩, fun _ ⟨y, e⟩ => ⟨_, (congrArg Subtype.val (h2 y)).trans e⟩⟩)
      obtain ⟨t, e⟩ := this z.2
      exact ⟨t, Subtype.ext e⟩
  exact H.of_iso (.refl _) (.refl _) (.refl _) (asIso Λ) (by simp [RingHom.algebraMap_toAlgebra]) (by simp)
    ((H.inl_desc _ _ w).trans (Category.id_comp _).symm) ((H.inr_desc _ _ w).trans (Category.id_comp _).symm)

theorem aux_decl_428 {d : Derivation K L L} {k : ℕ} (g : Δ.aux_sym_8606 R Q d k) : ∃ (D : Subring (L × M))
    (i : ∀ b, Δ.ring R b →+* D), Function.Injective ((RingHom.fst L M).comp D.subtype) ∧
      ∀ b y, (i b y).1 = (y.1, φ.χ b y) := by
  have aux_sym_1305 : Δ.f ≠ 0 := g.tr.ne_zero
  let v : Δ.ring R true := ⟨Δ.f⁻¹, (g.mem true).2⟩
  have aux_sym_6589 : v.1 * Δ.f = 1 := inv_mul_cancel₀ aux_sym_1305
  have hx : φ.χ true v * φ.x = 1 := by simpa using (φ.overlap 1 v 1 (by simp [aux_sym_6589])).symm
  have hv' : ∀ n : ℕ, v.1 ^ n * Δ.f ^ n = 1 := fun n => by rw [← mul_pow, aux_sym_6589, one_pow]
  have hx' : ∀ n : ℕ, φ.χ true v ^ n * φ.x ^ n = 1 := fun n => by rw [← mul_pow, hx, one_pow]
  let D : Subring (L × M) :=
    { carrier := {z | ∃ (n : ℕ) (y : Δ.ring R true), z.1 = y.1 * Δ.f ^ n ∧ z.2 = φ.χ true y * φ.x ^ n}
      mul_mem' := fun ⟨n, y, a, b⟩ ⟨n', y', a', b'⟩ => ⟨n + n', y * y', by
        rw [Prod.fst_mul, a, a', Subring.coe_mul]; ring, by rw [Prod.snd_mul, b, b', map_mul]; ring⟩
      one_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := fun ⟨n, y, a, b⟩ ⟨n', y', a', b'⟩ => ⟨n + n', y * v ^ n' + y' * v ^ n, by
        rw [Prod.fst_add, a, a']; push_cast
        linear_combination (-y.1 * Δ.f ^ n) * hv' n' - y'.1 * Δ.f ^ n' * hv' n, by
        rw [Prod.snd_add, b, b']; simp only [map_add, map_mul, map_pow]
        linear_combination (-φ.χ true y * φ.x ^ n) * hx' n' - φ.χ true y' * φ.x ^ n' * hx' n⟩
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      neg_mem' := fun ⟨n, y, a, b⟩ => ⟨n, -y, by simp [a], by simp [b]⟩ }
  have le : Δ.ring R false ≤ D.map (RingHom.fst L M) := aux_lem_7105.2
    ⟨fun a h => ⟨(_, _), ⟨0, ⟨_, alg_hom_mem_of_subring_lem h⟩, rfl, rfl⟩, by simp⟩, by
      rintro _ ⟨i, rfl⟩
      refine ⟨(_, _), ⟨2, ⟨_, aux_sym_6336 ⟨i, rfl⟩⟩, rfl, rfl⟩, ?_⟩
      change Δ.e i / (Δ.η * Δ.f ^ 2) * Δ.f ^ 2 = Δ.e i / Δ.η
      rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_1305)]⟩
  have mem : ∀ b (y : Δ.ring R b), (y.1, φ.χ b y) ∈ D := fun b y => by
    cases b
    · obtain ⟨z, ⟨n, y', a, -⟩, e⟩ := le y.2
      exact ⟨n, y', e.symm.trans a, φ.overlap y y' n (e.symm.trans a)⟩
    · exact ⟨0, y, by simp, by simp⟩
  refine ⟨D, fun b => ((Δ.ring R b).subtype.prod (φ.χ b)).codRestrict D (mem b), ?_, fun _ _ => rfl⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, n, y, a, b⟩ (h : z.1 = 0)
  have : y = 0 := Subtype.ext ((mul_eq_zero.1 (a.symm.trans h)).resolve_right (pow_ne_zero n aux_sym_1305))
  exact Subtype.ext (Prod.ext h (by simpa [this] using b))

theorem aux_mem_lem_1421 (c : AuxStruct121 K L m) {s : Set L} (h : c.φ ∈ gen R s) (h' : c.z ∈ gen R s) (p : K[X][X])
    (hp : ∀ i j, (p.coeff i).coeff j ∈ R) : c.val p ∈ gen R s := by
  rw [AuxStruct121.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (alg_hom_mem_of_subring_lem (hp i j)) (pow_mem h _)

theorem aux_lem_7012 {d : Derivation K L L} {k : ℕ} (g : Δ.aux_sym_8606 R Q d k) (b : Bool) (r : Ideal (Δ.ring R b))
    (hr : r ≠ ⊤) : ∃ c ∈ Δ.aux_sym_10633 b, ∃ h a : Δ.ring R b, h.1 = c.val c.h ∧ a.1 = c.aux_decl_124 Q ∧ h ∉ r ∧
      ∀ O : Subring L, Δ.ring R b ≤ O → h.1⁻¹ ∈ O → c.ring R ≤ O := by
  have hφ : ∀ c ∈ Δ.aux_sym_10633 b, c.φ ∈ Δ.ring R b := fun c hc => (g.aux_sym_7565 b c hc).1 ▸ (g.mem b).2
  have hh : ∀ c ∈ Δ.aux_sym_10633 b, c.val c.h ∈ Δ.ring R b := fun c hc =>
    aux_mem_lem_1421 c (hφ c hc) (g.aux_sym_7565 b c hc).2.2.1 _ fun i j => ((g.aux_sym_7565 b c hc).2.1.coeff i j).2
  obtain ⟨β, hβ, e⟩ := g.cover b
  obtain ⟨c, hc⟩ : ∃ c : Δ.aux_sym_10633 b, (⟨_, hh c c.2⟩ : Δ.ring R b) ∉ r := by
    by_contra! H
    refine hr ((Ideal.eq_top_iff_one r).2 ?_)
    have : (1 : Δ.ring R b) = ∑ c : Δ.aux_sym_10633 b, ⟨β c, hβ c⟩ * ⟨_, hh c c.2⟩ := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_coe_sort]; rfl)
    rw [this]
    exact sum_mem fun c _ => r.mul_mem_left _ (H c)
  have ha : c.1.aux_decl_124 Q ∈ Δ.ring R b := by
    rw [AuxStruct121.aux_decl_124]
    rcases e : c.1.aux_sym_6215 with _ | j
    · exact one_mem _
    · exact sub_mem (hφ c c.2) (alg_hom_mem_of_subring_lem (((g.aux_sym_7565 b c c.2).2.1.point j e).2.1 _ (.inl rfl)).2)
  refine ⟨c, c.2, _, ⟨_, ha⟩, rfl, rfl, hc, fun O h h' => aux_lem_7105.2 ⟨fun a m => h (alg_hom_mem_of_subring_lem m), ?_⟩⟩
  rintro _ (rfl | rfl | rfl)
  exacts [h (hφ c c.2), h (g.aux_sym_7565 b c c.2).2.2.1, h']

end aux_sym_5167.AuxNs99.AuxNs1128
