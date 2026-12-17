import Proofs.Matrix.MatrixIdealRingHom9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 MvPolynomial
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem aux_decl_456 (h : AuxNs4262 p O) (k : (aux_sym_6695 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (aux_lem_465 h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, aux_lem_4324 h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem aux_sym_94 (h : AuxNs4262 p O) (k : (aux_sym_6695 p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := aux_decl_456 h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem of_coprime_lem_15 (h : IsAdicComplete (aux_sym_6695 p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (aux_lem_11361 h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev aux_sym_9820 (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem eq_of_ring_hom_lem_88 {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (aux_sym_9820 t) = y.comp (aux_sym_9820 t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem aux_sym_21 (aux_sym_10091 : aux_sym_8415) (w : aux_sym_4396 p W) (h : AuxNs4262 p R) {t : Fin m → R} (aux_sym_4369 : AuxNs2954 p (aux_sym_9820 t)) : ∃ (U : aux_sym_8950 p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (aux_sym_6695 p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := aux_sym_94 w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := aux_sym_10091 p _ R (MvPolynomial (Fin m) W) _ w.1 h aux_sym_4369 (aux_sym_9820 X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (eq_of_ring_hom_lem_88 (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem aux_sym_6127 (el : aux_sym_8539) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (w : aux_sym_4396 p W) (h : AuxNs4262 p R) {t : Fin m → R} (aux_sym_4369 : AuxNs2954 p (aux_sym_9820 t)) {U : aux_sym_8950 p W m} {x : R →+* U.S}
    (aux_sym_6249 : ∀ i, x (t i) = U.t i) (o : AuxNs4262 p O) (k : (aux_sym_6695 p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.aux_sym_4509, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id aux_sym_4369
  obtain ⟨n, a, b, e1, e2⟩ := aux_sym_2 _ _ f f1
  choose s hs using mk_surjective (I := aux_sym_6695 p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (aux_sym_6249 l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (aux_sym_9820 t) = ξ.comp (aux_sym_9820 t) := eq_of_ring_hom_lem_88 fun l => (congrArg z (aux_sym_6249 l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (aux_sym_6671.aux_sym_6522.aux_le_lem ξ) r = mk (aux_sym_6695 p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := aux_sym_6671.aux_sym_6522.aux_le_lem ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h aux_sym_4369 _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (aux_sym_6671.aux_sym_6522.aux_le_lem (z.comp x))) (Ideal.quotientMap _ ξ (aux_sym_6671.aux_sym_6522.aux_le_lem ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((aux_lem_4324 w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (aux_lem_11361 o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using of_ring_hom_lem_150 (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N M : ℕ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem aux_lem_32148 (a : aux_sym_9729 e L) : AuxNs2954 p (aux_sym_9820 a.t) := by
  obtain ⟨f, f1, f2⟩ := a.aux_sym_4369
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = aux_sym_6695 p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem of_ring_hom_coprime_lem_2 {E₀} {a a' : aux_sym_9729 e (3 * M)} (r : aux_sym_9152 e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : AuxNs5395 e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ aux_sym_444 Γ', aux_decl_482 e N α y → AuxNs2322 e N a a' κ α y (e.ι.comp ξ) (e.ι.comp aux_sym_444) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ aux_sym_444 Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, aux_sym_444, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := aux_decl_638 r c h h' o t
  exact (aux_lem_25522 e.ι (k α y _ _ _ o t)).trans (aux_eq_lem_13763 _ _ _ _ _ f).dvd
theorem aux_sym_3553 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_638 : aux_sym_8605) (aux_sym_4369 : auxDef_9301) (up : auxDef_14146) : ringHomDef_171 :=
  aux_lem_24481 aux_sym_638 <| aux_lem_24481 aux_sym_4369 <| aux_lem_24481 up <| aux_decl_580 fun D 𝒞 p _ e _ h3 _ up _ aux_sym_4369 _ ⟨E₀, aux_sym_638⟩ M aux_sym_3979 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c aux_sym_9701 η g κ x _ x' Γ aux_sym_7136 _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := aux_sym_21 aux_sym_10091 (aux_sym_8840 w e.toLoc) ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_lem_32148 a')
  obtain ⟨y₀, aux_sym_2778, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := aux_sym_10091 p _ _ U.S η aux_decl_168 ⟨c.aux_sym_6746, c.aux_sym_7045⟩ (aux_sym_4369 M aux_sym_3979 c aux_sym_9701 M aux_sym_3979 a' m' η g 1 aux_lem_1492 aux_sym_7136) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 aux_sym_2778.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : aux_sym_5046 e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        aux_sym_5046 e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have aux_sym_1850 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : aux_sym_5046 e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := aux_sym_6127 el aux_sym_2 cl (aux_sym_8840 w e.toLoc) ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_lem_32148 a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : aux_sym_5046 e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ aux_decl_482 e N α r ∧
      AuxNs2322 e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := of_ring_hom_coprime_lem_2 aux_sym_638 aux_sym_3979 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ aux_sym_444 Δ s t =>
        (q (aux_sym_444, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨aux_sym_444, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = aux_sym_444)
      refine Dvd.dvd.trans (aux_lem_18726 e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c aux_sym_9701 η g (e.ι.comp (z.comp ζ)) _ _ aux_sym_7136 t.2.1
      rw [map_pow, map_natCast, aux_eq_lem_13763, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (aux_lem_17054 h3 (dvd_mul_right _ _) aux_sym_7136 n ?_)
      rwa [← aux_sym_1850 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, aux_sym_1850] at this

def ringHomDef_4 : Prop := primeDef_117 fun {_ _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  AuxNs4262 p O → (aux_sym_6695 p O).IsMaximal → AuxNs5395 e N a a' κ j x x' Γ → aux_sym_7730 e a j x
theorem aux_lem_13352 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : auxDef_12116) (aux_sym_638 : aux_sym_8605) (nb : aux_sym_4453) : ringHomDef_4 :=
  aux_lem_24481 aux_sym_638 <| aux_lem_24481 nb <| aux_decl_580 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, aux_sym_638⟩ M aux_sym_3979 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := aux_sym_21 aux_sym_10091 (aux_sym_8840 w e.toLoc) ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_32148 a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := aux_sym_158 (aux_sym_8840 w e.toLoc) aux_sym_4847 o.2 k.isPrime y₀
  rw [h1.aux_sym_4775] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using aux_sym_6127 el aux_sym_2 cl (aux_sym_8840 w e.toLoc) ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_32148 a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.aux_sym_7508 (e.ι.comp s.1) r E} 1 (fun F q => of_ring_hom_coprime_lem_2 aux_sym_638 aux_sym_3979 m m' P 1 F fun α r ξ aux_sym_444 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M aux_sym_3979 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def ringHomDef_43 : Prop := primeDef_117 fun {_ _ p _} e _ => auxDef_2781 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, aux_sym_8272 p φ φ (RingHom.id O) →
  aux_sym_7730 e a j x → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → ∃ (J : aux_sym_1547 e) (φ₀ : _) (I : aux_sym_10610 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), AuxNs6498.Lift a φ₀ ∧ aux_sym_2733 a J I.x ∧ aux_sym_8272 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (un : auxDef_7272) (nb : aux_sym_4453) (hf : aux_decl_312) : ringHomDef_43 :=
  aux_lem_24481 nb <| aux_lem_24481 hf <| aux_decl_580 fun D 𝒞 p _ e _ h3 _ hf _ nb M aux_sym_3979 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M aux_sym_3979 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (aux_sym_4847 p _ _ U (aux_sym_8840 w e.toLoc)).2.2.2.2.1 (aux_decl_814 e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (eq_of_ring_hom_lem_158 y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (eq_of_ring_hom_lem_158 π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := aux_sym_9222
  have := o.2.1.isPrime
  obtain ⟨Q, -, aux_sym_1323, aux_sym_1492⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((aux_sym_6695 p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (of_ring_hom_lem_150 v (aux_sym_8421 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' aux_decl_168 J.pad ((aux_sym_7858 p _ _ V (aux_sym_8840 w e.toLoc)).1 _ _ t1) φ v Q o aux_sym_1323 aux_sym_1492
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.aux_sym_4775, ← t1.aux_sym_4775, r2]; rfl⟩

end aux_sym_6671.aux_sym_6390
