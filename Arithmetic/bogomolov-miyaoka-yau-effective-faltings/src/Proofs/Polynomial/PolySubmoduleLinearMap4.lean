import Proofs.IntermediateField.IntermediateFieldDerivationPolyMem4

namespace aux_sym_5167.AuxNs99.AuxNs2821
open aux_sym_6463.V IsLocalRing Polynomial AuxNs1801 TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

noncomputable def auxDef_12042 (S : Set (AuxNs5 L W)) (C : Subring L) (h : ∀ V ∈ S, ∀ x ∈ C, x ∈ V.V) :
    C →+ ∀ V : S, V.1.auxDef_206 where
  toFun x V := V.1.aux_sym_27 x
  map_zero' := funext fun V => V.1.aux_sym_2057
  map_add' x y := funext fun V => V.1.aux_sym_3771 (h _ V.2 _ x.2) (h _ V.2 _ y.2)

theorem aux_sym_925 (V : AuxNs5 L W) (a : W) {x : L} (hx : x ∈ V.V) :
    V.aux_sym_27 (algebraMap K L a * x) = residue W a • V.aux_sym_27 x := by
  rw [V.aux_sym_6601 ((V.above _).2 a.2) hx, V.aux_sym_4371, Algebra.smul_def]

noncomputable def submoduleDef_108 (S : Set (AuxNs5 L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V) :
    Submodule (ResidueField W) (∀ V : S, V.1.auxDef_206) :=
  { (auxDef_12042 S _ h).range with
    smul_mem' := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := residue_surjective c
      exact ⟨⟨_, mul_mem (alg_hom_mem_of_subring_lem a.2) x.2⟩, funext fun V => aux_sym_925 V.1 a (h _ V.2 _ x.2)⟩ }

theorem aux_iff_lem_938 {S : Set (AuxNs5 L W)} {s : Set L} {h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V}
    {y : ∀ V : S, V.1.auxDef_206} : y ∈ submoduleDef_108 S s h ↔ ∃ x ∈ gen W.toSubring s, ∀ V : S, V.1.aux_sym_27 x = y V :=
  ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrFun e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, funext e⟩⟩

theorem aux_lem_19153 {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (AuxNs5 L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen R s, x ∈ V.V) :
    ∃ Φ : Ω ⊗[R] gen R s →+ Ω ⊗[ResidueField W] ∀ V : S, V.1.auxDef_206, ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ fun V => V.1.aux_sym_27 x := by
  refine ⟨liftAddHom ((AddMonoidHom.compHom' (auxDef_12042 S _ h)).comp (LinearMap.toAddMonoidHom'.comp
    (TensorProduct.mk (ResidueField W) Ω _).toAddMonoidHom)) fun r ω x => ?_, fun ω x => rfl⟩
  change (r • ω) ⊗ₜ[ResidueField W] auxDef_12042 S _ h x = ω ⊗ₜ auxDef_12042 S _ h (r • x)
  rw [Algebra.smul_def r ω, ← c, ← Algebra.smul_def, smul_tmul]
  exact congrArg _ (funext fun V => (aux_sym_925 V.1 ⟨r, hR r.2⟩ (h _ V.2 _ x.2)).symm)

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L]

theorem aux_lem_33464 (h : AuxStruct132) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ x : L} (hφ : Transcendental K φ)
    (hx : x ∈ aux_sym_2147 W.toSubring φ) (h0 : ∀ V ∈ aux_decl_481 W φ, V.aux_sym_27 x = 0) :
    ∃ a : W, residue W a = 0 ∧ ∃ y ∈ aux_sym_2147 W.toSubring φ, x = algebraMap K L a * y := by
  obtain ⟨fin, ne, -, -, c1, -⟩ := h.closure K L W hW _ hφ
  choose a ha using fun V => ((h.basic K L W hW).2.2.1 V).2.1 x
  obtain ⟨V, hV, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  obtain ⟨h1, h2⟩ := (c1 x).1 hx
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, map_zero _, 0, zero_mem _, (mul_zero _).symm⟩
  have a0 : algebraMap K L (a V) ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have lt := (V.aux_lem_5454 (h2 V hV)).1 (h0 V hV)
  rw [ha] at lt
  have mem := (V.V.valuation_le_one_iff _).1 lt.le
  refine ⟨⟨a V, (V.above _).1 mem⟩, ?_, algebraMap K L (a V)⁻¹ * x, (c1 _).2 ⟨mul_mem (alg_hom_mem_lem_15 trivial) h1,
    fun V' hV' => ?_⟩, by rw [map_inv₀, mul_inv_cancel_left₀ a0]⟩
  · apply (algebraMap (ResidueField W) V.auxDef_206).injective
    rw [← V.aux_sym_4371, map_zero]
    exact (V.aux_lem_5454 mem).2 lt
  · rw [← V'.V.valuation_le_one_iff, map_mul, ha, ← map_mul, ← map_mul, V'.V.valuation_le_one_iff, V'.above,
      ← W.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm V' hV') zero_le

theorem aux_lem_455 (h : AuxStruct132) (hW : ∀ q : ℚ, (q : K) ∈ W) {f x y : L} (hf : Transcendental K f)
    (hx : x ∈ aux_sym_2147 W.toSubring f) (hy : y ∈ aux_sym_2147 W.toSubring f⁻¹) (e : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 x = V.aux_sym_27 y) :
    ∃ c, ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 x = algebraMap (ResidueField W) V.auxDef_206 c := by
  obtain ⟨-, ⟨V₀, h₀⟩, inv, -⟩ := h.closure K L W hW _ hf
  obtain ⟨_, _, hc, hb, -⟩ := h.basic K L W hW
  have key : ∀ U : ValuationSubring L, ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧ ∃ z ∈ aux_sym_2147 W.toSubring φ,
      ∀ V ∈ aux_decl_481 W f, z ∈ V.V ∧ V.aux_sym_27 z = V.aux_sym_27 x := fun U => (U.mem_or_inv_mem f).elim
    (fun m => ⟨f, by simp, m, x, hx, fun V hV => ⟨aux_lem_18066 V.above hV.1 hx, rfl⟩⟩)
    fun m => ⟨f⁻¹, by simp, m, y, hy, fun V hV => ⟨aux_lem_18066 V.above (inv.ge hV).1 hy, (e V hV).symm⟩⟩
  have const : ∀ V ∈ aux_decl_481 W f, ∃ c, algebraMap (ResidueField W) V.auxDef_206 c = V.aux_sym_27 x := fun V hV => by
    have := (hc V).1
    by_contra c
    have tr : Transcendental (ResidueField W) (V.aux_sym_27 x) := alg_hom_iff_lem_7.2 c
    obtain ⟨P, hP⟩ := aux_lem_5192 (t := (V.aux_sym_27 x)⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
    obtain ⟨φ, -, m, z, hz, hz'⟩ := key (AuxNs364.ring ⟨V, P⟩)
    have le : P.1 (V.aux_sym_27 z) ≤ 1 := (((hb ⟨V, P⟩).2 z).2.1.1 (aux_lem_18066 (hb _).1 m hz)).2
    rw [(hz' V hV).2] at le
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      fun e => c ⟨0, by rw [e, map_zero]⟩))] at hP
    exact hP.not_ge le
  obtain ⟨c, hc₀⟩ := const V₀ h₀
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := h.connected K L W hW f hf {V ∈ aux_decl_481 W f | V.aux_sym_27 x = algebraMap (ResidueField W) V.auxDef_206 (residue W a)}
    (Set.sep_subset _ _) ⟨V₀, h₀, hc₀.symm⟩ fun b b' m m' l => ⟨m', ?_⟩
  · exact ⟨_, fun V hV => (this.ge hV).2⟩
  obtain ⟨φ, hφ, h_step_8143, z, hz, hz'⟩ := key b.ring
  obtain ⟨l1, -, -, -, -, -, -, aux_sym_1247, -⟩ := h.fld_2605 K L W hW f hf b.ring (hb b).1
  have r : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 (z - algebraMap K L a) = V.aux_sym_27 x - algebraMap (ResidueField W) V.auxDef_206 (residue W a) :=
    fun V hV => by rw [V.aux_eq_lem_5028 (hz' V hV).1 ((V.above _).2 a.2), (hz' V hV).2, V.aux_sym_4371]
  have := ((aux_sym_1247 _ (hb b').1).1 l (z - algebraMap K L a) ((l1 φ hφ h_step_8143 _).2 ⟨1, one_mem _, map_one _, by
    rw [one_mul]; exact sub_mem hz (alg_hom_mem_lem_15 a.2)⟩)).2 (((hb b).2 _).2.2.2
      ⟨sub_mem (hz' _ m.1).1 ((b.1.above _).2 a.2), by rw [r _ m.1, m.2, sub_self, map_zero]; exact zero_lt_one⟩)
  have lt := (((hb b').2 _).2.2.1 this).2
  obtain ⟨c, hc'⟩ := const _ m'
  rw [r _ m'] at lt
  rw [← eq_of_alg_hom_lem_251 b'.2 (a := c) (by rw [hc', sub_self, map_zero]; exact zero_lt_one) lt, hc']

end aux_sym_5167.AuxNs99.AuxNs2821
