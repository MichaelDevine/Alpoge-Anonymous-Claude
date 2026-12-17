import Proofs.MvPolynomial.MvpolyPolyLaurent11
import Proofs.Valuation.ValuationMvpolyMatrix8
import Proofs.Derivation.DerivationMvpolyPoly69

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A AuxStruct54 MvPolynomial
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N d k : ℕ} {a a' : aux_sym_9729 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (aux_sym_5046 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : aux_sym_5046 e.s.N B}
  {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {E E' : AuxStruct153 e} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem aux_decl_421 {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)
theorem aux_lem_24013 (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using h))
theorem aux_sym_9398 {ξ} {Γ : aux_sym_5046 e.s.N ℂ} (o : a'.aux_sym_7508 ξ y E') (h : aux_sym_10430 D D d α) (u : (p : ℂ) ^ k • (E' * aux_decl_38 α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : aux_sym_3583 e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : aux_sym_5046 e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * aux_decl_38 α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : aux_sym_5046 e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : aux_sym_5046 e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_4216 h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (aux_decl_421 (K := ℂ) (p := p) k) (congrFun (eq_of_complex_lem_511 o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def aux_sym_10258 (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : aux_sym_5046 e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.aux_sym_7508 x y E ∧ a'.aux_sym_7508 x' (aux_sym_79 α y) E' ∧ (p : ℂ) ^ k • (E' * aux_decl_38 α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : aux_sym_5046 e.s.N P} (T : aux_sym_3127 a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem ring_hom_eq_lem_25 [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, aux_sym_10258 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, aux_sym_8218, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, aux_sym_8218, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // aux_sym_10258 k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.aux_sym_8060 x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, aux_sym_5944⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using aux_sym_5944 Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => aux_sym_5944 _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem of_ring_hom_lem_86 (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, aux_sym_10258 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    aux_sym_10258 k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := ring_hom_eq_lem_25 T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => aux_lem_7563 _ (aux_lem_4247 T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.aux_sym_8060 _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def aux_sym_8066 (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : aux_sym_5046 e.s.N P) : aux_sym_4504.AuxNs297 e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def aux_sym_8907 : aux_sym_5046 e.s.N (aux_sym_4504.AuxNs297 e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : aux_sym_5046 e.s.N P)
theorem aux_eq_lem_14523 : (aux_sym_8066 j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem aux_eq_lem_2534 (r) : aux_sym_8066 j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem aux_eq_lem_953 (r) : aux_sym_8066 j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem aux_eq_lem_11895 : (aux_sym_8907 a a').map (aux_sym_8066 j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem aux_decl_78 {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem aux_sym_341 {n : ℕ} (f : P →+* B) : (1 : aux_sym_5046 n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem complex_eq_lem_486 {Γ : aux_sym_5046 e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (aux_decl_421 N)], by
    rw [smul_smul, mul_div_cancel₀ _ (aux_decl_421 N)]⟩
theorem aux_sym_205 {α₀ o} (l : 0 < L) (h : normDef_41 L (aux_sym_4055 p α₀) κ) : α ∈ AuxNs2220 e.w D L N o α₀ ↔ aux_sym_10430 D D (p ^ N) α ∧ normDef_41 L (aux_sym_4055 p α) κ ∧ (o → auxDef_12172 e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => aux_lem_30736 (of_prime_lem_86 aux_decl_168 u) h, fun u => aux_lem_19064 l (aux_lem_30736 u (aux_lem_4726 h))⟩)
variable {a a' : aux_sym_9729 e (3 * M)} (aux_sym_3979 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include aux_sym_3979 m m'
theorem aux_sym_216 (o : Prop) [CommRing K] [Nontrivial K] (χ : aux_sym_4504.AuxNs297 e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → auxDef_12172 e.w D α) →
    AuxNs2322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, normDef_41 (3 * M) (aux_sym_4055 p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, aux_sym_3127 a a' (AuxNs2220 e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, aux_sym_10258 k (AuxNs2220 e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : aux_sym_4504.AuxNs297 e a a') ^ (2 * N) • 1) ((p : aux_sym_4504.AuxNs297 e a a') ^ k • aux_sym_8907 a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, normDef_41 (3 * M) (aux_sym_4055 p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.fld_1150.tg M aux_sym_3979 a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := complex_eq_lem_486 (k := k) t
  refine u (aux_sym_8066 e.ι x x' Γ) ⟨aux_eq_lem_14523 .., α, (aux_sym_205 (aux_lem_24013 aux_sym_3979) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (aux_eq_lem_2534 ..).symm,
    funext fun r => (aux_eq_lem_953 ..).symm, o, o', c1, ?_⟩
  rw [aux_decl_78, aux_decl_78, aux_decl_78, aux_decl_78, aux_sym_341, aux_sym_341, aux_eq_lem_11895, Matrix.mul_smul, Matrix.mul_one, c2]
theorem aux_sym_9845 (o : Prop) {ξ aux_sym_444 Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → auxDef_12172 e.w D α) → AuxNs2322 e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ aux_sym_444 Γ f = 0) : ∃ α y, (o → auxDef_12172 e.w D α) ∧ AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := aux_sym_216 aux_sym_3979 m m' o (aux_sym_8066 e.ι ξ aux_sym_444 Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := of_ring_hom_lem_86 T _ (aux_eq_lem_14523 ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (aux_eq_lem_2534 ..)
  obtain rfl : x' = aux_sym_444 := RingHom.ext fun r => (congrFun h2 r).trans (aux_eq_lem_953 ..)
  obtain ⟨t1, t2, v⟩ := (aux_sym_205 (aux_lem_24013 aux_sym_3979) g).1 u
  rw [aux_decl_78, aux_decl_78, aux_decl_78, aux_decl_78, aux_sym_341, aux_sym_341, aux_eq_lem_11895, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (aux_decl_421 (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem aux_sym_299 (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : AuxNs14 e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), AuxNs6498.AuxStruct9 a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := aux_sym_216 aux_sym_3979 m m' False (aux_sym_8066 j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := ring_hom_eq_lem_25 T (i.comp (aux_sym_8066 j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (aux_eq_lem_2534 ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (aux_eq_lem_953 ..))
  rw [aux_decl_78, aux_decl_78, aux_sym_341, RingHom.coe_comp, ← Matrix.map_map, aux_eq_lem_11895, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => of_ring_hom_lem_103 i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    of_ring_hom_lem_103 i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (aux_decl_168.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := aux_sym_195 i O
  obtain ⟨S, s, t⟩ := T.aux_sym_2926 l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit aux_sym_3979 m m' in
theorem aux_sym_446 : ringHomDef_139 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ aux_sym_3979 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := aux_sym_9845 aux_sym_3979 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := aux_sym_9845 aux_sym_3979 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    aux_sym_299 aux_sym_3979 m m'⟩⟩

end aux_sym_6671.aux_sym_6390.aux_sym_1455
